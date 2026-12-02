use std::sync::Arc;

use checking::tree as checking_tree;
use smol_str::{SmolStr, format_smolstr};

use crate::ast::{
    Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal,
    NumberLiteral, SourceSpan,
};
use crate::convert::binder::convert_binder;
use crate::convert::evidence::{convert_evidence_var, prim_undefined_expr};
use crate::convert::{ConvertContext, ConvertResult};
use crate::meta::Meta;
use crate::ps_string::PsString;
use crate::simplify_type::TypeSimplifier;
use crate::types::{CoreFnType, ModuleName, Qualified};

pub fn convert_value_declaration<Q>(
    context: &mut ConvertContext<'_, Q>,
    type_id: checking::TypeId,
    value: &checking_tree::ValueDeclaration,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let skolems: Vec<(checking::core::ForallBinderId, checking::TypeId)> = value
        .abstractions
        .iter()
        .filter_map(|abs| match abs {
            checking_tree::DeclarationAbstraction::Type { binder, rigid } => Some((*binder, *rigid)),
            _ => None,
        })
        .collect();
    let body_type = context.simplify_body_type(type_id, &skolems)?;
    let body = convert_equations(context, &value.equations, &body_type, span)?;
    wrap_declaration_abstractions(context, &value.abstractions, body, &body_type, span)
}

pub fn convert_equations<Q>(
    context: &mut ConvertContext<'_, Q>,
    equations: &[checking_tree::Equation],
    decl_type: &CoreFnType,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    if equations.is_empty() {
        return Err(context.unsupported("value declaration has no equations".to_owned()));
    }

    let mut arg_types = Vec::new();
    let mut current_ty = strip_leading_foralls_and_constraints(decl_type);
    let max_arity = equations.iter().map(|eq| eq.binders.len()).max().unwrap_or(0);
    for _ in 0..max_arity {
        arg_types.push(current_ty.clone());
        current_ty = TypeSimplifier::<Q>::peel_function_arg(&current_ty)
            .unwrap_or(CoreFnType::Any);
    }
    let result_ty = current_ty;

    if let [equation] = equations {
        let can_inline_direct = equation.guarded_expression.alternatives.len() == 1
            && equation.guarded_expression.alternatives[0].pattern_guards.is_empty();
        if can_inline_direct {
            let body = convert_where_expression(
                context,
                &equation.guarded_expression.alternatives[0].where_expression,
            )?;
            return wrap_lambda_binders(context, &equation.binders, body, &arg_types, span);
        }
    }

    let mut param_names = Vec::with_capacity(max_arity);
    let mut param_exprs = Vec::with_capacity(max_arity);
    for pos in 0..max_arity {
        let name = context.fresh_local("v");
        let binder_ty = equations
            .iter()
            .find_map(|eq| eq.binders.get(pos))
            .map(|&b| context.simplify_type(context.checked.tree[b].type_id))
            .transpose()?;
        let var_expr = Expr::Var {
            ann: Ann::with_type(span, binder_ty),
            value: Qualified::local(SmolStr::clone(&name)),
        };
        param_names.push(name);
        param_exprs.push(var_expr);
    }

    let mut alts = Vec::with_capacity(equations.len());
    for eq in equations {
        let mut binders = Vec::with_capacity(max_arity);
        for &b in eq.binders.iter() {
            binders.push(convert_binder(context, b)?);
        }
        let supplied = binders.len();
        while binders.len() < max_arity {
            binders.push(Binder::NullBinder { ann: Ann::span(span) });
        }
        let trailing_args: Vec<Expr> = param_exprs.iter().skip(supplied).cloned().collect();
        let guarded = convert_guarded_alt_with_trailing(
            context,
            &eq.guarded_expression,
            &trailing_args,
            span,
        )?;
        alts.push((binders, guarded));
    }

    let mut case_expr = if max_arity == 0 {
        convert_zero_arity_guarded(context, equations, &result_ty, span)?
    } else {
        desugar_case_alternatives(context, param_exprs, alts, Some(result_ty), span)?
    };

    for (pos, name) in param_names.into_iter().enumerate().rev() {
        let fn_ty = arg_types.get(pos).cloned();
        case_expr = Expr::Abs {
            ann: Ann::with_type(span, fn_ty),
            argument: name,
            body: Box::new(case_expr),
        };
    }
    Ok(case_expr)
}

fn convert_zero_arity_guarded<Q>(
    context: &mut ConvertContext<'_, Q>,
    equations: &[checking_tree::Equation],
    result_ty: &CoreFnType,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let mut all_guarded_alts = Vec::new();
    for eq in equations {
        for alt in eq.guarded_expression.alternatives.iter() {
            all_guarded_alts.push(alt);
        }
    }
    desugar_guarded_slice(context, &all_guarded_alts, &[], Some(result_ty.clone()), None, span)
}

fn wrap_declaration_abstractions<Q>(
    context: &mut ConvertContext<'_, Q>,
    abstractions: &[checking_tree::DeclarationAbstraction],
    mut body: Expr,
    decl_type: &CoreFnType,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let Some(last_evidence) = abstractions
        .iter()
        .rposition(|abs| matches!(abs, checking_tree::DeclarationAbstraction::Evidence { .. }))
    else {
        if !matches!(body, Expr::Abs { .. }) {
            body.annotation_mut().expr_type = Some(decl_type.clone());
        } else {
            body.annotation_mut().expr_type = Some(decl_type.clone());
        }
        return Ok(body);
    };

    let prefix = &abstractions[..=last_evidence];
    let mut layers: Vec<(SmolStr, Option<CoreFnType>)> = Vec::new();
    let mut current_ty = Some(decl_type.clone());

    for abs in prefix {
        match abs {
            checking_tree::DeclarationAbstraction::Type { .. } => {}
            checking_tree::DeclarationAbstraction::Evidence { binder, .. } => {
                let ident = context.evidence_binder_ident(*binder)?;
                layers.push((ident, current_ty.clone()));
                current_ty = current_ty
                    .as_ref()
                    .and_then(|ty| TypeSimplifier::<Q>::peel_constraint(ty));
            }
            checking_tree::DeclarationAbstraction::Argument => {
                let (arg_ident, inner) = match body {
                    Expr::Abs { argument, body: inner, .. } => (argument, *inner),
                    other => {
                        let fresh = context.fresh_local("v");
                        let applied = Expr::App {
                            ann: Ann::span(span),
                            abstraction: Box::new(other),
                            argument: Box::new(Expr::Var {
                                ann: Ann::span(span),
                                value: Qualified::local(SmolStr::clone(&fresh)),
                            }),
                        };
                        (fresh, applied)
                    }
                };
                layers.push((arg_ident, current_ty.clone()));
                current_ty = current_ty
                    .as_ref()
                    .and_then(|ty| TypeSimplifier::<Q>::peel_function_arg(ty));
                body = inner;
            }
        }
    }

    for (ident, layer_ty) in layers.into_iter().rev() {
        body = Expr::Abs {
            ann: Ann::with_type(span, layer_ty),
            argument: ident,
            body: Box::new(body),
        };
    }
    Ok(body)
}

fn wrap_lambda_binders<Q>(
    context: &mut ConvertContext<'_, Q>,
    binders: &[checking_tree::BinderId],
    mut body: Expr,
    fn_types: &[CoreFnType],
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    for (index, &binder_id) in binders.iter().enumerate().rev() {
        let fn_ty = fn_types.get(index).cloned();
        let binder_span = context.binder_span(binder_id);
        let unwrapped = unwrap_typed_binder(&checked.tree, binder_id);
        match &checked.tree[unwrapped].kind {
            checking_tree::BinderKind::Variable => {
                let ident = context.checked_binder_ident(unwrapped);
                body = Expr::Abs {
                    ann: Ann::with_type(binder_span, fn_ty),
                    argument: ident,
                    body: Box::new(body),
                };
            }
            checking_tree::BinderKind::Wildcard => {
                let ident = SmolStr::new("$__unused");
                body = Expr::Abs {
                    ann: Ann::with_type(binder_span, fn_ty),
                    argument: ident,
                    body: Box::new(body),
                };
            }
            _ => {
                let fresh = context.fresh_local("v");
                let param_ty = context.simplify_type(checked.tree[binder_id].type_id)?;
                let body_ty = body.annotation().expr_type.clone();
                let converted_binder = convert_binder(context, binder_id)?;
                let case_expr = Expr::Case {
                    ann: Ann::with_type(span, body_ty),
                    expressions: vec![Expr::Var {
                        ann: Ann::with_type(binder_span, Some(param_ty)),
                        value: Qualified::local(SmolStr::clone(&fresh)),
                    }],
                    alternatives: vec![CaseAlternative {
                        binders: vec![converted_binder],
                        result: CaseResult::Unguarded(body),
                    }],
                };
                body = Expr::Abs {
                    ann: Ann::with_type(binder_span, fn_ty),
                    argument: fresh,
                    body: Box::new(case_expr),
                };
            }
        }
    }
    Ok(body)
}

fn unwrap_typed_binder(
    tree: &checking_tree::CheckedTree,
    mut binder_id: checking_tree::BinderId,
) -> checking_tree::BinderId {
    while let checking_tree::BinderKind::Typed { binder, .. } = tree[binder_id].kind {
        binder_id = binder;
    }
    binder_id
}

pub fn convert_expression<Q>(
    context: &mut ConvertContext<'_, Q>,
    expression_id: checking_tree::ExpressionId,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    let expression = &checked.tree[expression_id];
    let span = context.expression_span(expression_id);
    let expr_type = Some(context.simplify_type(expression.type_id)?);

    match &expression.kind {
        checking_tree::ExpressionKind::String { value, .. } => Ok(Expr::Literal {
            ann: Ann::with_type(span, expr_type),
            value: Literal::String(PsString::from_code_units(value.as_utf16().to_vec())),
        }),
        checking_tree::ExpressionKind::Char { value } => Ok(Expr::Literal {
            ann: Ann::with_type(span, expr_type),
            value: Literal::Char(*value),
        }),
        checking_tree::ExpressionKind::Boolean { value } => Ok(Expr::Literal {
            ann: Ann::with_type(span, expr_type),
            value: Literal::Boolean(*value),
        }),
        checking_tree::ExpressionKind::Integer { value } => Ok(Expr::Literal {
            ann: Ann::with_type(span, expr_type),
            value: Literal::Int(*value),
        }),
        checking_tree::ExpressionKind::Number { value } => {
            let cleaned = value.replace('_', "");
            let parsed = cleaned.parse::<f64>().unwrap_or(0.0);
            Ok(Expr::Literal {
                ann: Ann::with_type(span, expr_type),
                value: Literal::Number(NumberLiteral(parsed)),
            })
        }
        checking_tree::ExpressionKind::Array { elements } => {
            let mut converted = Vec::with_capacity(elements.len());
            for &element in elements.iter() {
                converted.push(convert_expression(context, element)?);
            }
            Ok(Expr::Literal {
                ann: Ann::with_type(span, expr_type),
                value: Literal::Array(converted),
            })
        }
        checking_tree::ExpressionKind::Record { fields } => {
            let mut converted = Vec::with_capacity(fields.len());
            for field in fields.iter() {
                let (label, expr_id) = match field {
                    checking_tree::RecordExpressionField::Field { label, expression }
                    | checking_tree::RecordExpressionField::Pun { label, expression, .. } => {
                        (label, *expression)
                    }
                };
                let value = convert_expression(context, expr_id)?;
                converted.push((PsString::from_utf8(label.as_str()), value));
            }
            Ok(Expr::Literal {
                ann: Ann::with_type(span, expr_type),
                value: Literal::Object(converted),
            })
        }
        checking_tree::ExpressionKind::RecordAccess { record, labels } => {
            let mut current = convert_expression(context, *record)?;
            let count = labels.len();
            for (idx, label) in labels.iter().enumerate() {
                let ps_label = PsString::from_utf8(label.as_str());
                let field_ty = if idx + 1 == count {
                    expr_type.clone()
                } else {
                    current
                        .annotation()
                        .expr_type
                        .as_ref()
                        .and_then(|ty| context.simplifier.record_field_type(ty, &ps_label))
                };
                current = Expr::Accessor {
                    ann: Ann::with_type(span, field_ty),
                    field_name: ps_label,
                    expression: Box::new(current),
                };
            }
            Ok(current)
        }
        checking_tree::ExpressionKind::RecordUpdate { record, updates } => {
            let target_expr = convert_expression(context, *record)?;
            convert_record_update(context, target_expr, updates, expression.type_id, expr_type, span)
        }
        checking_tree::ExpressionKind::Constructor { resolution } => {
            let &(file_id, term_id) = resolution;
            let (_, ctor_name, meta) = context.constructor_info(file_id, term_id)?;
            let mod_name = context.module_name_of(file_id)?;
            context.record_referenced_module(file_id)?;
            Ok(Expr::Var {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type,
                    meta: Some(meta),
                    usage: None,
                },
                value: Qualified::by_module(ModuleName::parse(&mod_name), ctor_name),
            })
        }
        checking_tree::ExpressionKind::Variable { resolution }
        | checking_tree::ExpressionKind::RecordPun { resolution, .. } => {
            convert_variable(context, *resolution, expr_type, span)
        }
        checking_tree::ExpressionKind::Section { binder } => {
            let ident = context.checked_binder_ident(*binder);
            Ok(Expr::Var { ann: Ann::with_type(span, expr_type), value: Qualified::local(ident) })
        }
        checking_tree::ExpressionKind::TypeApplication { function, argument } => {
            let inner = convert_expression(context, *function)?;
            let type_argument = context.simplify_type(*argument)?;
            Ok(Expr::TypeApp {
                ann: Ann::with_type(span, expr_type),
                expression: Box::new(inner),
                type_argument,
            })
        }
        checking_tree::ExpressionKind::EvidenceApplication { function, evidence, constraint } => {
            let fn_expr = convert_expression(context, *function)?;
            let arg_expr = convert_evidence_var(context, *evidence, Some(*constraint), span)?;
            Ok(Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type,
                    meta: Some(Meta::IsSyntheticApp),
                    usage: None,
                },
                abstraction: Box::new(fn_expr),
                argument: Box::new(arg_expr),
            })
        }
        checking_tree::ExpressionKind::EvidenceAbstraction { binder, expression: inner } => {
            let ident = context.evidence_binder_ident(*binder)?;
            let body = convert_expression(context, *inner)?;
            Ok(Expr::Abs {
                ann: Ann::with_type(span, expr_type),
                argument: ident,
                body: Box::new(body),
            })
        }
        checking_tree::ExpressionKind::TermApplication { function, argument } => {
            let fn_expr = convert_expression(context, *function)?;
            let arg_expr = convert_expression(context, *argument)?;
            if is_negate_min_int(&fn_expr, &arg_expr) {
                return Ok(Expr::Literal {
                    ann: Ann::with_type(span, expr_type),
                    value: Literal::Int(-2147483648),
                });
            }
            let meta = if is_synthetic_app_arg(&arg_expr) {
                Some(Meta::IsSyntheticApp)
            } else {
                None
            };
            Ok(Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type,
                    meta,
                    usage: None,
                },
                abstraction: Box::new(fn_expr),
                argument: Box::new(arg_expr),
            })
        }
        checking_tree::ExpressionKind::Lambda { binders, expression: inner } => {
            let body = convert_expression(context, *inner)?;
            let mut fn_types = Vec::with_capacity(binders.len());
            let mut current_ty = expr_type.clone().unwrap_or(CoreFnType::Any);
            for _ in binders.iter() {
                fn_types.push(current_ty.clone());
                current_ty = TypeSimplifier::<Q>::peel_function_arg(&current_ty)
                    .unwrap_or(CoreFnType::Any);
            }
            wrap_lambda_binders(context, binders, body, &fn_types, span)
        }
        checking_tree::ExpressionKind::IfThenElse { condition, then, else_ } => {
            let cond_expr = convert_expression(context, *condition)?;
            let then_expr = convert_expression(context, *then)?;
            let else_expr = convert_expression(context, *else_)?;
            let bool_ann = Ann::with_type(span, Some(CoreFnType::Boolean));
            Ok(Expr::Case {
                ann: Ann::with_type(span, expr_type),
                expressions: vec![cond_expr],
                alternatives: vec![
                    CaseAlternative {
                        binders: vec![Binder::LiteralBinder {
                            ann: bool_ann.clone(),
                            literal: Literal::Boolean(true),
                        }],
                        result: CaseResult::Unguarded(then_expr),
                    },
                    CaseAlternative {
                        binders: vec![Binder::NullBinder { ann: bool_ann }],
                        result: CaseResult::Unguarded(else_expr),
                    },
                ],
            })
        }
        checking_tree::ExpressionKind::Case { scrutinees, alternatives } => {
            let mut converted_scruts = Vec::with_capacity(scrutinees.len());
            for &scrut in scrutinees.iter() {
                converted_scruts.push(convert_expression(context, scrut)?);
            }
            let mut alts = Vec::with_capacity(alternatives.len());
            for alt in alternatives.iter() {
                let mut binders = Vec::with_capacity(alt.binders.len());
                for &b in alt.binders.iter() {
                    binders.push(convert_binder(context, b)?);
                }
                let guarded = convert_guarded_alt_with_trailing(
                    context,
                    &alt.guarded_expression,
                    &[],
                    span,
                )?;
                alts.push((binders, guarded));
            }
            desugar_case_alternatives(context, converted_scruts, alts, expr_type, span)
        }
        checking_tree::ExpressionKind::Let { bindings, expression: inner } => {
            let body = convert_expression(context, *inner)?;
            convert_let_bindings(context, bindings, body, false, span)
        }
        checking_tree::ExpressionKind::Error => {
            Err(context.unsupported(format!("error expression {expression_id:?}")))
        }
    }
}

fn convert_record_update<Q>(
    context: &mut ConvertContext<'_, Q>,
    target_expr: Expr,
    updates: &[checking_tree::RecordExpressionUpdate],
    result_type_id: checking::TypeId,
    result_type: Option<CoreFnType>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let has_branch = updates
        .iter()
        .any(|u| matches!(u, checking_tree::RecordExpressionUpdate::Branch { .. }));

    let mut updated_labels = Vec::new();
    for update in updates {
        match update {
            checking_tree::RecordExpressionUpdate::Leaf { label, .. }
            | checking_tree::RecordExpressionUpdate::Branch { label, .. } => {
                updated_labels.push(PsString::from_utf8(label.as_str()));
            }
            checking_tree::RecordExpressionUpdate::Error => {
                return Err(context.unsupported("error record update".to_owned()));
            }
        }
    }

    let copy = context.simplifier.unchanged_record_fields(result_type_id, &updated_labels)?;

    if !has_branch {
        let mut converted_updates = Vec::with_capacity(updates.len());
        for update in updates {
            let checking_tree::RecordExpressionUpdate::Leaf { label, expression } = update else {
                continue;
            };
            let val = convert_expression(context, *expression)?;
            converted_updates.push((PsString::from_utf8(label.as_str()), val));
        }
        return Ok(Expr::ObjectUpdate {
            ann: Ann::with_type(span, result_type),
            expression: Box::new(target_expr),
            copy,
            updates: converted_updates,
        });
    }

    let (bound_var, wrap_let) = match &target_expr {
        Expr::Var { value, .. } if matches!(value.qualifier, crate::types::QualifiedBy::SourcePos(_)) => {
            (target_expr.clone(), None)
        }
        _ => {
            let temp = context.fresh_local("u");
            let temp_ty = target_expr.annotation().expr_type.clone();
            let var_expr = Expr::Var {
                ann: Ann::with_type(span, temp_ty.clone()),
                value: Qualified::local(SmolStr::clone(&temp)),
            };
            (var_expr, Some((temp, temp_ty, target_expr)))
        }
    };

    let mut converted_updates = Vec::with_capacity(updates.len());
    for update in updates {
        match update {
            checking_tree::RecordExpressionUpdate::Leaf { label, expression } => {
                let val = convert_expression(context, *expression)?;
                converted_updates.push((PsString::from_utf8(label.as_str()), val));
            }
            checking_tree::RecordExpressionUpdate::Branch { label, updates: nested } => {
                let ps_label = PsString::from_utf8(label.as_str());
                let field_ty = result_type
                    .as_ref()
                    .and_then(|ty| context.simplifier.record_field_type(ty, &ps_label));
                let accessed = Expr::Accessor {
                    ann: Ann::with_type(span, field_ty.clone()),
                    field_name: ps_label.clone(),
                    expression: Box::new(bound_var.clone()),
                };
                let nested_expr = convert_nested_branch_update(
                    context,
                    accessed,
                    nested,
                    field_ty,
                    span,
                )?;
                converted_updates.push((ps_label, nested_expr));
            }
            checking_tree::RecordExpressionUpdate::Error => {
                return Err(context.unsupported("error record update".to_owned()));
            }
        }
    }

    let update_expr = Expr::ObjectUpdate {
        ann: Ann::with_type(span, result_type.clone()),
        expression: Box::new(bound_var),
        copy,
        updates: converted_updates,
    };

    if let Some((temp, temp_ty, rhs)) = wrap_let {
        Ok(Expr::Let {
            ann: Ann::with_type(span, result_type),
            binds: vec![Bind::NonRec(Binding {
                ann: Ann::with_type(span, temp_ty),
                identifier: temp,
                expression: rhs,
            })],
            expression: Box::new(update_expr),
        })
    } else {
        Ok(update_expr)
    }
}

fn convert_nested_branch_update<Q>(
    context: &mut ConvertContext<'_, Q>,
    target_expr: Expr,
    updates: &[checking_tree::RecordExpressionUpdate],
    record_ty: Option<CoreFnType>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let mut updated_labels = Vec::new();
    for update in updates {
        match update {
            checking_tree::RecordExpressionUpdate::Leaf { label, .. }
            | checking_tree::RecordExpressionUpdate::Branch { label, .. } => {
                updated_labels.push(PsString::from_utf8(label.as_str()));
            }
            checking_tree::RecordExpressionUpdate::Error => {
                return Err(context.unsupported("error record update".to_owned()));
            }
        }
    }

    let copy = match &record_ty {
        Some(CoreFnType::Record(row)) => match row.as_ref() {
            CoreFnType::Row { fields, tail: None } => Some(
                fields
                    .iter()
                    .filter(|f| !updated_labels.contains(&f.label))
                    .map(|f| f.label.clone())
                    .collect(),
            ),
            _ => None,
        },
        _ => None,
    };

    let has_branch = updates
        .iter()
        .any(|u| matches!(u, checking_tree::RecordExpressionUpdate::Branch { .. }));

    if !has_branch {
        let mut converted_updates = Vec::with_capacity(updates.len());
        for update in updates {
            let checking_tree::RecordExpressionUpdate::Leaf { label, expression } = update else {
                continue;
            };
            let val = convert_expression(context, *expression)?;
            converted_updates.push((PsString::from_utf8(label.as_str()), val));
        }
        return Ok(Expr::ObjectUpdate {
            ann: Ann::with_type(span, record_ty),
            expression: Box::new(target_expr),
            copy,
            updates: converted_updates,
        });
    }

    let temp = context.fresh_local("u");
    let var_expr = Expr::Var {
        ann: Ann::with_type(span, record_ty.clone()),
        value: Qualified::local(SmolStr::clone(&temp)),
    };
    let mut converted_updates = Vec::with_capacity(updates.len());
    for update in updates {
        match update {
            checking_tree::RecordExpressionUpdate::Leaf { label, expression } => {
                let val = convert_expression(context, *expression)?;
                converted_updates.push((PsString::from_utf8(label.as_str()), val));
            }
            checking_tree::RecordExpressionUpdate::Branch { label, updates: nested } => {
                let ps_label = PsString::from_utf8(label.as_str());
                let field_ty = record_ty
                    .as_ref()
                    .and_then(|ty| context.simplifier.record_field_type(ty, &ps_label));
                let accessed = Expr::Accessor {
                    ann: Ann::with_type(span, field_ty.clone()),
                    field_name: ps_label.clone(),
                    expression: Box::new(var_expr.clone()),
                };
                let nested_expr =
                    convert_nested_branch_update(context, accessed, nested, field_ty, span)?;
                converted_updates.push((ps_label, nested_expr));
            }
            checking_tree::RecordExpressionUpdate::Error => {
                return Err(context.unsupported("error record update".to_owned()));
            }
        }
    }

    let update_expr = Expr::ObjectUpdate {
        ann: Ann::with_type(span, record_ty.clone()),
        expression: Box::new(var_expr),
        copy,
        updates: converted_updates,
    };
    Ok(Expr::Let {
        ann: Ann::with_type(span, record_ty.clone()),
        binds: vec![Bind::NonRec(Binding {
            ann: Ann::with_type(span, record_ty),
            identifier: temp,
            expression: target_expr,
        })],
        expression: Box::new(update_expr),
    })
}

fn convert_variable<Q>(
    context: &mut ConvertContext<'_, Q>,
    resolution: checking_tree::VariableResolution,
    expr_type: Option<CoreFnType>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    match resolution {
        checking_tree::VariableResolution::Generated(binder_id) => {
            let ident = context.checked_binder_ident(binder_id);
            Ok(Expr::Var { ann: Ann::with_type(span, expr_type), value: Qualified::local(ident) })
        }
        checking_tree::VariableResolution::Source(source) => match source {
            lowering::TermVariableResolution::Binder(binder_id) => {
                let ident = context.source_binder_ident(binder_id);
                Ok(Expr::Var {
                    ann: Ann::with_type(span, expr_type),
                    value: Qualified::local(ident),
                })
            }
            lowering::TermVariableResolution::Let(let_id) => {
                let ident = context.let_binding_ident(let_id);
                Ok(Expr::Var {
                    ann: Ann::with_type(span, expr_type),
                    value: Qualified::local(ident),
                })
            }
            lowering::TermVariableResolution::RecordPun(pun_id) => {
                let ident = context.record_pun_ident(pun_id);
                Ok(Expr::Var {
                    ann: Ann::with_type(span, expr_type),
                    value: Qualified::local(ident),
                })
            }
            lowering::TermVariableResolution::Reference(file_id, term_id) => {
                let (ident, is_foreign) = context.term_reference_info(file_id, term_id)?;
                let mod_name = context.module_name_of(file_id)?;
                context.record_referenced_module(file_id)?;
                Ok(Expr::Var {
                    ann: Ann {
                        source_span: span,
                        comments: Vec::new(),
                        expr_type,
                        meta: (is_foreign || file_id != context.file_id).then_some(Meta::IsForeign),
                        usage: None,
                    },
                    value: Qualified::by_module(ModuleName::parse(&mod_name), ident),
                })
            }
        },
    }
}

enum ConvertedGuarded {
    Direct(CaseResult),
    Complex(Vec<ConvertedGuardedAlt>),
}

struct ConvertedGuardedAlt {
    guards: Vec<ConvertedGuard>,
    body: Expr,
}

enum ConvertedGuard {
    Boolean(Expr),
    Pattern { binder: Binder, expression: Expr },
}

fn convert_guarded_alt_with_trailing<Q>(
    context: &mut ConvertContext<'_, Q>,
    guarded: &checking_tree::GuardedExpression,
    trailing_args: &[Expr],
    span: SourceSpan,
) -> ConvertResult<ConvertedGuarded>
where
    Q: checking::ExternalQueries,
{
    if let [alt] = guarded.alternatives.as_ref()
        && alt.pattern_guards.is_empty()
    {
        let mut expr = convert_where_expression(context, &alt.where_expression)?;
        expr = apply_trailing_args(expr, trailing_args, span);
        return Ok(ConvertedGuarded::Direct(CaseResult::Unguarded(expr)));
    }

    let is_simple_boolean = guarded.alternatives.iter().all(|alt| {
        alt.pattern_guards.len() == 1
            && matches!(alt.pattern_guards[0], checking_tree::PatternGuard::Boolean { .. })
    });

    if is_simple_boolean {
        let mut pairs = Vec::with_capacity(guarded.alternatives.len());
        for alt in guarded.alternatives.iter() {
            let checking_tree::PatternGuard::Boolean { expression } = &alt.pattern_guards[0] else {
                unreachable!()
            };
            let guard = convert_expression(context, *expression)?;
            let mut body = convert_where_expression(context, &alt.where_expression)?;
            body = apply_trailing_args(body, trailing_args, span);
            pairs.push(GuardedExpr { guard, expression: body });
        }
        return Ok(ConvertedGuarded::Direct(CaseResult::Guarded(pairs)));
    }

    let mut converted_alts = Vec::with_capacity(guarded.alternatives.len());
    for alt in guarded.alternatives.iter() {
        let mut guards = Vec::with_capacity(alt.pattern_guards.len());
        for guard in alt.pattern_guards.iter() {
            match guard {
                checking_tree::PatternGuard::Boolean { expression } => {
                    guards.push(ConvertedGuard::Boolean(convert_expression(context, *expression)?));
                }
                checking_tree::PatternGuard::Pattern { binder, expression, .. } => {
                    let expr = convert_expression(context, *expression)?;
                    let binder = convert_binder(context, *binder)?;
                    guards.push(ConvertedGuard::Pattern { binder, expression: expr });
                }
            }
        }
        let mut body = convert_where_expression(context, &alt.where_expression)?;
        body = apply_trailing_args(body, trailing_args, span);
        converted_alts.push(ConvertedGuardedAlt { guards, body });
    }
    Ok(ConvertedGuarded::Complex(converted_alts))
}

fn desugar_case_alternatives<Q>(
    context: &mut ConvertContext<'_, Q>,
    scrutinees: Vec<Expr>,
    alternatives: Vec<(Vec<Binder>, ConvertedGuarded)>,
    result_type: Option<CoreFnType>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let all_direct = alternatives.iter().all(|(_, g)| matches!(g, ConvertedGuarded::Direct(_)));
    if all_direct {
        let alts = alternatives
            .into_iter()
            .map(|(binders, g)| {
                let ConvertedGuarded::Direct(result) = g else { unreachable!() };
                CaseAlternative { binders, result }
            })
            .collect();
        return Ok(Expr::Case {
            ann: Ann::with_type(span, result_type),
            expressions: scrutinees,
            alternatives: alts,
        });
    }

    let mut let_binds = Vec::new();
    let mut scrut_vars = Vec::with_capacity(scrutinees.len());
    for scrut in scrutinees {
        match &scrut {
            Expr::Var { value, .. }
                if matches!(value.qualifier, crate::types::QualifiedBy::SourcePos(_)) =>
            {
                scrut_vars.push(scrut);
            }
            _ => {
                let temp = context.fresh_local("s");
                let ty = scrut.annotation().expr_type.clone();
                let_binds.push(Bind::NonRec(Binding {
                    ann: Ann::with_type(span, ty.clone()),
                    identifier: SmolStr::clone(&temp),
                    expression: scrut,
                }));
                scrut_vars.push(Expr::Var {
                    ann: Ann::with_type(span, ty),
                    value: Qualified::local(temp),
                });
            }
        }
    }

    let mut acc: Option<Expr> = None;
    for (binders, guarded) in alternatives.into_iter().rev() {
        let null_binders: Vec<Binder> = scrut_vars
            .iter()
            .map(|s| Binder::NullBinder {
                ann: Ann::with_type(span, s.annotation().expr_type.clone()),
            })
            .collect();

        match guarded {
            ConvertedGuarded::Direct(CaseResult::Unguarded(body)) => {
                let mut case_alts = vec![CaseAlternative {
                    binders,
                    result: CaseResult::Unguarded(body),
                }];
                if let Some(fallback) = acc {
                    case_alts.push(CaseAlternative {
                        binders: null_binders,
                        result: CaseResult::Unguarded(fallback),
                    });
                }
                acc = Some(Expr::Case {
                    ann: Ann::with_type(span, result_type.clone()),
                    expressions: scrut_vars.clone(),
                    alternatives: case_alts,
                });
            }
            ConvertedGuarded::Direct(CaseResult::Guarded(pairs)) => {
                let mut case_alts = vec![CaseAlternative {
                    binders,
                    result: CaseResult::Guarded(pairs),
                }];
                if let Some(fallback) = acc {
                    case_alts.push(CaseAlternative {
                        binders: null_binders,
                        result: CaseResult::Unguarded(fallback),
                    });
                }
                acc = Some(Expr::Case {
                    ann: Ann::with_type(span, result_type.clone()),
                    expressions: scrut_vars.clone(),
                    alternatives: case_alts,
                });
            }
            ConvertedGuarded::Complex(guarded_alts) => {
                let (fail_ident, fail_bind, fail_call) = match acc {
                    Some(fallback) => {
                        let fail_name = context.fresh_local("fail");
                        let bind = Bind::NonRec(Binding {
                            ann: Ann::span(span),
                            identifier: SmolStr::clone(&fail_name),
                            expression: Expr::Abs {
                                ann: Ann::span(span),
                                argument: SmolStr::new("$__unused"),
                                body: Box::new(fallback),
                            },
                        });
                        let call = Expr::App {
                            ann: Ann::with_type(span, result_type.clone()),
                            abstraction: Box::new(Expr::Var {
                                ann: Ann::span(span),
                                value: Qualified::local(SmolStr::clone(&fail_name)),
                            }),
                            argument: Box::new(prim_undefined_expr(context, span)),
                        };
                        (Some(fail_name), Some(bind), Some(call))
                    }
                    None => (None, None, None),
                };

                let _ = fail_ident;
                let guarded_body = lower_complex_guarded_alts(
                    context,
                    guarded_alts,
                    result_type.clone(),
                    fail_call.clone(),
                    span,
                );
                let mut case_alts = vec![CaseAlternative {
                    binders,
                    result: CaseResult::Unguarded(guarded_body),
                }];
                if let Some(call) = fail_call {
                    case_alts.push(CaseAlternative {
                        binders: null_binders,
                        result: CaseResult::Unguarded(call),
                    });
                }
                let case_node = Expr::Case {
                    ann: Ann::with_type(span, result_type.clone()),
                    expressions: scrut_vars.clone(),
                    alternatives: case_alts,
                };
                acc = Some(match fail_bind {
                    Some(bind) => Expr::Let {
                        ann: Ann::with_type(span, result_type.clone()),
                        binds: vec![bind],
                        expression: Box::new(case_node),
                    },
                    None => case_node,
                });
            }
        }
    }

    let result_expr = acc.unwrap_or_else(|| Expr::Case {
        ann: Ann::with_type(span, result_type.clone()),
        expressions: scrut_vars,
        alternatives: Vec::new(),
    });

    if let_binds.is_empty() {
        Ok(result_expr)
    } else {
        Ok(Expr::Let {
            ann: Ann::with_type(span, result_type),
            binds: let_binds,
            expression: Box::new(result_expr),
        })
    }
}

fn lower_complex_guarded_alts<Q>(
    context: &mut ConvertContext<'_, Q>,
    guarded_alts: Vec<ConvertedGuardedAlt>,
    result_type: Option<CoreFnType>,
    outer_fail_call: Option<Expr>,
    span: SourceSpan,
) -> Expr
where
    Q: checking::ExternalQueries,
{
    let mut next_expr = outer_fail_call;
    for alt in guarded_alts.into_iter().rev() {
        if alt.guards.is_empty() {
            next_expr = Some(alt.body);
            continue;
        }
        let (fail_bind, fail_call) = match next_expr {
            Some(fallback) if alt.guards.len() > 1 => {
                let fail_name = context.fresh_local("gfail");
                let bind = Bind::NonRec(Binding {
                    ann: Ann::span(span),
                    identifier: SmolStr::clone(&fail_name),
                    expression: Expr::Abs {
                        ann: Ann::span(span),
                        argument: SmolStr::new("$__unused"),
                        body: Box::new(fallback),
                    },
                });
                let call = Expr::App {
                    ann: Ann::with_type(span, result_type.clone()),
                    abstraction: Box::new(Expr::Var {
                        ann: Ann::span(span),
                        value: Qualified::local(fail_name),
                    }),
                    argument: Box::new(prim_undefined_expr(context, span)),
                };
                (Some(bind), Some(call))
            }
            other => (None, other),
        };

        let mut body = alt.body;
        for guard in alt.guards.into_iter().rev() {
            match guard {
                ConvertedGuard::Boolean(cond) => {
                    let bool_ann = Ann::with_type(span, Some(CoreFnType::Boolean));
                    let mut alts = vec![CaseAlternative {
                        binders: vec![Binder::LiteralBinder {
                            ann: bool_ann.clone(),
                            literal: Literal::Boolean(true),
                        }],
                        result: CaseResult::Unguarded(body),
                    }];
                    if let Some(call) = &fail_call {
                        alts.push(CaseAlternative {
                            binders: vec![Binder::NullBinder { ann: bool_ann }],
                            result: CaseResult::Unguarded(call.clone()),
                        });
                    }
                    body = Expr::Case {
                        ann: Ann::with_type(span, result_type.clone()),
                        expressions: vec![cond],
                        alternatives: alts,
                    };
                }
                ConvertedGuard::Pattern { binder, expression } => {
                    let scrut_ty = expression.annotation().expr_type.clone();
                    let mut alts = vec![CaseAlternative {
                        binders: vec![binder],
                        result: CaseResult::Unguarded(body),
                    }];
                    if let Some(call) = &fail_call {
                        alts.push(CaseAlternative {
                            binders: vec![Binder::NullBinder {
                                ann: Ann::with_type(span, scrut_ty),
                            }],
                            result: CaseResult::Unguarded(call.clone()),
                        });
                    }
                    body = Expr::Case {
                        ann: Ann::with_type(span, result_type.clone()),
                        expressions: vec![expression],
                        alternatives: alts,
                    };
                }
            }
        }
        next_expr = Some(match fail_bind {
            Some(bind) => Expr::Let {
                ann: Ann::with_type(span, result_type.clone()),
                binds: vec![bind],
                expression: Box::new(body),
            },
            None => body,
        });
    }
    next_expr.unwrap_or_else(|| prim_undefined_expr(context, span))
}

fn desugar_guarded_slice<Q>(
    context: &mut ConvertContext<'_, Q>,
    alts: &[&checking_tree::GuardedAlternative],
    trailing_args: &[Expr],
    result_type: Option<CoreFnType>,
    outer_fail: Option<Expr>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let mut converted_alts = Vec::with_capacity(alts.len());
    for alt in alts {
        let mut guards = Vec::with_capacity(alt.pattern_guards.len());
        for guard in alt.pattern_guards.iter() {
            match guard {
                checking_tree::PatternGuard::Boolean { expression } => {
                    guards.push(ConvertedGuard::Boolean(convert_expression(context, *expression)?));
                }
                checking_tree::PatternGuard::Pattern { binder, expression, .. } => {
                    let expr = convert_expression(context, *expression)?;
                    let binder = convert_binder(context, *binder)?;
                    guards.push(ConvertedGuard::Pattern { binder, expression: expr });
                }
            }
        }
        let mut body = convert_where_expression(context, &alt.where_expression)?;
        body = apply_trailing_args(body, trailing_args, span);
        converted_alts.push(ConvertedGuardedAlt { guards, body });
    }
    Ok(lower_complex_guarded_alts(context, converted_alts, result_type, outer_fail, span))
}

pub fn convert_where_expression<Q>(
    context: &mut ConvertContext<'_, Q>,
    where_expr: &checking_tree::WhereExpression,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let body = convert_expression(context, where_expr.expression)?;
    let span = body.annotation().source_span;
    convert_let_bindings(context, &where_expr.bindings, body, true, span)
}

pub fn convert_let_bindings<Q>(
    context: &mut ConvertContext<'_, Q>,
    bindings: &checking_tree::LetBindings,
    mut body: Expr,
    is_where: bool,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    for chunk in bindings.chunks.iter().rev() {
        match chunk {
            checking_tree::LetBindingChunk::Pattern { binder, where_expression, .. } => {
                let rhs = convert_where_expression(context, where_expression)?;
                let converted_binder = convert_binder(context, *binder)?;
                let body_ty = body.annotation().expr_type.clone();
                body = Expr::Case {
                    ann: Ann::with_type(span, body_ty),
                    expressions: vec![rhs],
                    alternatives: vec![CaseAlternative {
                        binders: vec![converted_binder],
                        result: CaseResult::Unguarded(body),
                    }],
                };
            }
            checking_tree::LetBindingChunk::PatternError { source, .. } => {
                return Err(context.unsupported(format!("pattern binding error {source:?}")));
            }
            checking_tree::LetBindingChunk::Names { groups, .. } => {
                let mut binds = Vec::new();
                for group in groups.iter() {
                    if group.is_recursive() {
                        let mut rec_bindings = Vec::new();
                        for &source in group.as_slice() {
                            let Some(decl_id) = checked.tree.lookup_let(source) else {
                                return Err(context.unsupported(format!(
                                    "missing local declaration {source:?}"
                                )));
                            };
                            let decl = &checked.tree[decl_id];
                            let ident = context.let_binding_ident(source);
                            let decl_ty = context.simplify_type(decl.type_id)?;
                            let expr =
                                convert_value_declaration(context, decl.type_id, &decl.value, span)?;
                            rec_bindings.push(Binding {
                                ann: Ann::with_type(span, Some(decl_ty)),
                                identifier: ident,
                                expression: expr,
                            });
                        }
                        binds.push(Bind::Rec(rec_bindings));
                    } else {
                        for &source in group.as_slice() {
                            let Some(decl_id) = checked.tree.lookup_let(source) else {
                                return Err(context.unsupported(format!(
                                    "missing local declaration {source:?}"
                                )));
                            };
                            let decl = &checked.tree[decl_id];
                            let ident = context.let_binding_ident(source);
                            let decl_ty = context.simplify_type(decl.type_id)?;
                            let expr =
                                convert_value_declaration(context, decl.type_id, &decl.value, span)?;
                            binds.push(Bind::NonRec(Binding {
                                ann: Ann::with_type(span, Some(decl_ty)),
                                identifier: ident,
                                expression: expr,
                            }));
                        }
                    }
                }
                if !binds.is_empty() {
                    let body_ty = body.annotation().expr_type.clone();
                    body = Expr::Let {
                        ann: Ann {
                            source_span: span,
                            comments: Vec::new(),
                            expr_type: body_ty,
                            meta: is_where.then_some(Meta::IsWhere),
                            usage: None,
                        },
                        binds,
                        expression: Box::new(body),
                    };
                }
            }
        }
    }
    Ok(body)
}

fn apply_trailing_args(mut expr: Expr, args: &[Expr], span: SourceSpan) -> Expr {
    for arg in args {
        let ret_ty = expr.annotation().expr_type.as_ref().and_then(|ty| match ty {
            CoreFnType::Func { args: fn_args, ret } => match fn_args.as_slice() {
                [_] => Some(ret.as_ref().clone()),
                [_, rest @ ..] => {
                    Some(CoreFnType::Func { args: rest.to_vec(), ret: ret.clone() })
                }
                [] => None,
            },
            _ => None,
        });
        expr = Expr::App {
            ann: Ann::with_type(span, ret_ty),
            abstraction: Box::new(expr),
            argument: Box::new(arg.clone()),
        };
    }
    expr
}

fn strip_leading_foralls_and_constraints(ty: &CoreFnType) -> CoreFnType {
    match ty {
        CoreFnType::ForAll { body, .. } | CoreFnType::ConstrainedType { body, .. } => {
            strip_leading_foralls_and_constraints(body)
        }
        other => other.clone(),
    }
}

fn strip_type_apps(expr: &Expr) -> &Expr {
    match expr {
        Expr::TypeApp { expression, .. } => strip_type_apps(expression),
        other => other,
    }
}

fn is_qualified_value(expr: &Expr, module_dotted: &str, ident: &str) -> bool {
    match strip_type_apps(expr) {
        Expr::Var { value, .. } => match &value.qualifier {
            crate::types::QualifiedBy::ModuleName(mn) => {
                value.identifier == ident && mn.dotted() == module_dotted
            }
            crate::types::QualifiedBy::SourcePos(_) => false,
        },
        _ => false,
    }
}

fn is_negate_min_int(fn_expr: &Expr, arg_expr: &Expr) -> bool {
    let Expr::Literal { value: Literal::Int(2147483648), .. } = arg_expr else {
        return false;
    };
    let Expr::App { abstraction, argument, .. } = strip_type_apps(fn_expr) else {
        return false;
    };
    is_qualified_value(abstraction, "Data.Ring", "negate")
        && is_qualified_value(argument, "Data.Ring", "ringInt")
}

fn is_synthetic_app_arg(arg_expr: &Expr) -> bool {
    is_qualified_value(arg_expr, "Prim", "undefined")
}

pub fn mk_field_names(count: usize) -> Vec<SmolStr> {
    (0..count).map(|i| format_smolstr!("value{i}")).collect()
}
