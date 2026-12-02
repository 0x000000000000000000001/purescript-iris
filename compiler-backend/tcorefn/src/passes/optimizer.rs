use crate::ast::{
    Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal, Module,
};
use crate::meta::Meta;
use crate::simplify_type::move_quantifiers_to_front;
use crate::types::{ConstraintType, CoreFnType, QualifiedBy};

pub fn optimize_data_function_apply(mut module: Module) -> Module {
    module.decls = module.decls.into_iter().map(transform_bind).collect();
    module
}

pub fn normalize_type_app_spines(mut module: Module) -> Module {
    module.decls = module.decls.into_iter().map(normalize_bind).collect();
    module
}

fn transform_bind(bind: Bind) -> Bind {
    match bind {
        Bind::NonRec(binding) => Bind::NonRec(transform_binding(binding)),
        Bind::Rec(bindings) => Bind::Rec(bindings.into_iter().map(transform_binding).collect()),
    }
}

fn transform_binding(mut binding: Binding) -> Binding {
    binding.expression = transform_expr(binding.expression);
    binding
}

fn transform_expr(expr: Expr) -> Expr {
    let rewritten = match expr {
        Expr::Literal { ann, value } => {
            let value = match value {
                Literal::Array(items) => {
                    Literal::Array(items.into_iter().map(transform_expr).collect())
                }
                Literal::Object(fields) => Literal::Object(
                    fields.into_iter().map(|(k, v)| (k, transform_expr(v))).collect(),
                ),
                other => other,
            };
            Expr::Literal { ann, value }
        }
        Expr::Constructor { .. } | Expr::Var { .. } => expr,
        Expr::Accessor { ann, field_name, expression } => Expr::Accessor {
            ann,
            field_name,
            expression: Box::new(transform_expr(*expression)),
        },
        Expr::ObjectUpdate { ann, expression, copy, updates } => Expr::ObjectUpdate {
            ann,
            expression: Box::new(transform_expr(*expression)),
            copy,
            updates: updates.into_iter().map(|(k, v)| (k, transform_expr(v))).collect(),
        },
        Expr::Abs { ann, argument, body } => {
            Expr::Abs { ann, argument, body: Box::new(transform_expr(*body)) }
        }
        Expr::App { ann, abstraction, argument } => Expr::App {
            ann,
            abstraction: Box::new(transform_expr(*abstraction)),
            argument: Box::new(transform_expr(*argument)),
        },
        Expr::Case { ann, expressions, alternatives } => Expr::Case {
            ann,
            expressions: expressions.into_iter().map(transform_expr).collect(),
            alternatives: alternatives.into_iter().map(transform_case_alternative).collect(),
        },
        Expr::Let { ann, binds, expression } => Expr::Let {
            ann,
            binds: binds.into_iter().map(transform_bind).collect(),
            expression: Box::new(transform_expr(*expression)),
        },
        Expr::TypeApp { ann, expression, type_argument } => Expr::TypeApp {
            ann,
            expression: Box::new(transform_expr(*expression)),
            type_argument,
        },
    };
    simplify_identity_ordering_case(rewrite_apply(rewritten))
}

fn transform_case_alternative(alt: CaseAlternative) -> CaseAlternative {
    let result = match alt.result {
        CaseResult::Unguarded(e) => CaseResult::Unguarded(transform_expr(e)),
        CaseResult::Guarded(guards) => CaseResult::Guarded(
            guards
                .into_iter()
                .map(|GuardedExpr { guard, expression }| GuardedExpr {
                    guard: transform_expr(guard),
                    expression: transform_expr(expression),
                })
                .collect(),
        ),
    };
    CaseAlternative { binders: alt.binders, result }
}

enum ApplyHelper {
    Apply,
    ApplyFlipped,
}

fn applied_function(expr: &Expr) -> Option<ApplyHelper> {
    match expr {
        Expr::TypeApp { expression, .. } => applied_function(expression),
        Expr::Var { value, .. } => match &value.qualifier {
            QualifiedBy::ModuleName(mn) => {
                let segs = mn.segments();
                if segs.len() == 2
                    && segs[0] == "Data"
                    && segs[1] == "Function"
                {
                    if value.identifier == "apply" {
                        Some(ApplyHelper::Apply)
                    } else if value.identifier == "applyFlipped" {
                        Some(ApplyHelper::ApplyFlipped)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            QualifiedBy::SourcePos(_) => None,
        },
        _ => None,
    }
}

fn rewrite_apply(expr: Expr) -> Expr {
    match expr {
        Expr::App { ann, abstraction, argument } => match *abstraction {
            Expr::App { ann: inner_ann, abstraction: fn_expr, argument: x } => {
                match applied_function(&fn_expr) {
                    Some(ApplyHelper::Apply) => Expr::App { ann, abstraction: x, argument },
                    Some(ApplyHelper::ApplyFlipped) => {
                        Expr::App { ann, abstraction: argument, argument: x }
                    }
                    None => Expr::App {
                        ann,
                        abstraction: Box::new(Expr::App {
                            ann: inner_ann,
                            abstraction: fn_expr,
                            argument: x,
                        }),
                        argument,
                    },
                }
            }
            other => Expr::App { ann, abstraction: Box::new(other), argument },
        },
        other => other,
    }
}

fn is_ordering_eq_qual(q: &crate::types::Qualified) -> bool {
    match &q.qualifier {
        QualifiedBy::ModuleName(mn) => {
            let segs = mn.segments();
            segs.len() == 2 && segs[0] == "Data" && segs[1] == "Ordering" && q.identifier == "EQ"
        }
        QualifiedBy::SourcePos(_) => false,
    }
}

fn simplify_identity_ordering_case(expr: Expr) -> Expr {
    let is_identity = match &expr {
        Expr::Case { expressions, alternatives, .. }
            if expressions.len() == 1 && alternatives.len() == 2 =>
        {
            let alt0_ok = matches!(
                &alternatives[0],
                CaseAlternative {
                    binders,
                    result: CaseResult::Unguarded(Expr::Var { value, .. }),
                } if binders.len() == 1
                    && matches!(
                        &binders[0],
                        Binder::ConstructorBinder { constructor_name, binders: sub, .. }
                            if sub.is_empty() && is_ordering_eq_qual(constructor_name)
                    )
                    && is_ordering_eq_qual(value)
            );
            let alt1_ok = matches!(
                &alternatives[1],
                CaseAlternative {
                    binders,
                    result: CaseResult::Unguarded(Expr::Var { value, .. }),
                } if binders.len() == 1
                    && matches!(
                        &binders[0],
                        Binder::VarBinder { identifier, .. }
                            if matches!(value.qualifier, QualifiedBy::SourcePos(_))
                                && &value.identifier == identifier
                    )
            );
            alt0_ok && alt1_ok
        }
        _ => false,
    };
    if is_identity {
        let Expr::Case { mut expressions, .. } = expr else { unreachable!() };
        expressions.pop().unwrap()
    } else {
        expr
    }
}

fn normalize_bind(bind: Bind) -> Bind {
    match bind {
        Bind::NonRec(binding) => Bind::NonRec(normalize_binding(binding)),
        Bind::Rec(bindings) => Bind::Rec(bindings.into_iter().map(normalize_binding).collect()),
    }
}

fn normalize_binding(mut binding: Binding) -> Binding {
    binding.expression = normalize_expr(binding.expression);
    binding
}

fn normalize_expr(expr: Expr) -> Expr {
    let rewritten = match expr {
        Expr::Literal { ann, value } => {
            let value = match value {
                Literal::Array(items) => {
                    Literal::Array(items.into_iter().map(normalize_expr).collect())
                }
                Literal::Object(fields) => Literal::Object(
                    fields.into_iter().map(|(k, v)| (k, normalize_expr(v))).collect(),
                ),
                other => other,
            };
            Expr::Literal { ann, value }
        }
        Expr::Constructor { .. } | Expr::Var { .. } => expr,
        Expr::Accessor { ann, field_name, expression } => Expr::Accessor {
            ann,
            field_name,
            expression: Box::new(normalize_expr(*expression)),
        },
        Expr::ObjectUpdate { ann, expression, copy, updates } => Expr::ObjectUpdate {
            ann,
            expression: Box::new(normalize_expr(*expression)),
            copy,
            updates: updates.into_iter().map(|(k, v)| (k, normalize_expr(v))).collect(),
        },
        Expr::Abs { ann, argument, body } => {
            Expr::Abs { ann, argument, body: Box::new(normalize_expr(*body)) }
        }
        Expr::App { ann, abstraction, argument } => Expr::App {
            ann,
            abstraction: Box::new(normalize_expr(*abstraction)),
            argument: Box::new(normalize_expr(*argument)),
        },
        Expr::Case { ann, expressions, alternatives } => Expr::Case {
            ann,
            expressions: expressions.into_iter().map(normalize_expr).collect(),
            alternatives: alternatives.into_iter().map(normalize_case_alternative).collect(),
        },
        Expr::Let { ann, binds, expression } => Expr::Let {
            ann,
            binds: binds.into_iter().map(normalize_bind).collect(),
            expression: Box::new(normalize_expr(*expression)),
        },
        Expr::TypeApp { ann, expression, type_argument } => Expr::TypeApp {
            ann,
            expression: Box::new(normalize_expr(*expression)),
            type_argument,
        },
    };
    reorder_type_app_spine(rewritten)
}

fn normalize_case_alternative(alt: CaseAlternative) -> CaseAlternative {
    let result = match alt.result {
        CaseResult::Unguarded(e) => CaseResult::Unguarded(normalize_expr(e)),
        CaseResult::Guarded(guards) => CaseResult::Guarded(
            guards
                .into_iter()
                .map(|GuardedExpr { guard, expression }| GuardedExpr {
                    guard: normalize_expr(guard),
                    expression: normalize_expr(expression),
                })
                .collect(),
        ),
    };
    CaseAlternative { binders: alt.binders, result }
}

enum SpineStep {
    TypeApp(Ann, CoreFnType),
    SynthApp(Ann, Expr),
}

fn reorder_type_app_spine(expr: Expr) -> Expr {
    if !matches!(expr, Expr::TypeApp { .. }) {
        return expr;
    }

    let mut steps = Vec::new();
    let mut current = expr;
    loop {
        match current {
            Expr::TypeApp { ann, expression, type_argument } => {
                steps.push(SpineStep::TypeApp(ann, type_argument));
                current = *expression;
            }
            Expr::App { ann, abstraction, argument }
                if ann.meta == Some(Meta::IsSyntheticApp) =>
            {
                steps.push(SpineStep::SynthApp(ann, *argument));
                current = *abstraction;
            }
            other => {
                current = other;
                break;
            }
        }
    }
    steps.reverse();

    let has_synth = steps.iter().any(|step| matches!(step, SpineStep::SynthApp(..)));
    if !has_synth {
        return rebuild_spine_as_is(current, steps);
    }

    let num_type_apps = steps.iter().filter(|s| matches!(s, SpineStep::TypeApp(..))).count();
    let num_synth_apps = steps.len() - num_type_apps;
    let Some(base_ty) = current.annotation().expr_type.as_ref() else {
        return rebuild_spine_as_is(current, steps);
    };
    let (base_forall_count, base_constraint_count) = leading_forall_and_constraints(base_ty);
    if base_forall_count < num_type_apps || base_constraint_count < num_synth_apps {
        return rebuild_spine_as_is(current, steps);
    }

    let mut peeled: Vec<ConstraintType> = Vec::with_capacity(num_synth_apps);
    let mut peeled_before_type_app: Vec<usize> = Vec::with_capacity(num_type_apps);
    let mut prev_ty: Option<&CoreFnType> = Some(base_ty);
    for step in &steps {
        match step {
            SpineStep::TypeApp(ann, _) => {
                peeled_before_type_app.push(peeled.len());
                prev_ty = ann.expr_type.as_ref();
            }
            SpineStep::SynthApp(ann, _) => {
                let Some(constraint) = prev_ty.and_then(first_leading_constraint) else {
                    return rebuild_spine_as_is(current, steps);
                };
                peeled.push(constraint);
                prev_ty = ann.expr_type.as_ref();
            }
        }
    }

    let outer_orig_ty = match steps.last() {
        Some(SpineStep::TypeApp(ann, _)) | Some(SpineStep::SynthApp(ann, _)) => {
            ann.expr_type.clone()
        }
        None => None,
    };

    let mut type_apps = Vec::with_capacity(num_type_apps);
    let mut synth_apps = Vec::with_capacity(num_synth_apps);
    for step in steps {
        match step {
            SpineStep::TypeApp(ann, ty_arg) => type_apps.push((ann, ty_arg)),
            SpineStep::SynthApp(ann, arg) => synth_apps.push((ann, arg)),
        }
    }

    let mut acc = current;
    for ((mut ann, type_argument), peeled_count) in
        type_apps.into_iter().zip(peeled_before_type_app.into_iter())
    {
        if peeled_count > 0 {
            ann.expr_type = ann.expr_type.map(|t| prepend_constraints(t, &peeled[..peeled_count]));
        }
        acc = Expr::TypeApp { ann, expression: Box::new(acc), type_argument };
    }

    for (idx, (mut ann, argument)) in synth_apps.into_iter().enumerate() {
        let remaining = &peeled[idx + 1..];
        ann.expr_type = outer_orig_ty.clone().map(|t| prepend_constraints(t, remaining));
        acc = Expr::App { ann, abstraction: Box::new(acc), argument: Box::new(argument) };
    }

    acc
}

fn rebuild_spine_as_is(mut base: Expr, steps: Vec<SpineStep>) -> Expr {
    for step in steps {
        base = match step {
            SpineStep::TypeApp(ann, type_argument) => {
                Expr::TypeApp { ann, expression: Box::new(base), type_argument }
            }
            SpineStep::SynthApp(ann, argument) => Expr::App {
                ann,
                abstraction: Box::new(base),
                argument: Box::new(argument),
            },
        };
    }
    base
}

fn leading_forall_and_constraints(ty: &CoreFnType) -> (usize, usize) {
    match ty {
        CoreFnType::ForAll { vars, body } => {
            let constraints = match body.as_ref() {
                CoreFnType::ConstrainedType { constraints, .. } => constraints.len(),
                _ => 0,
            };
            (vars.len(), constraints)
        }
        CoreFnType::ConstrainedType { constraints, .. } => (0, constraints.len()),
        _ => (0, 0),
    }
}

fn first_leading_constraint(ty: &CoreFnType) -> Option<ConstraintType> {
    match ty {
        CoreFnType::ConstrainedType { constraints, .. } => constraints.first().cloned(),
        CoreFnType::ForAll { body, .. } => first_leading_constraint(body),
        _ => None,
    }
}

fn prepend_constraints(ty: CoreFnType, prefix: &[ConstraintType]) -> CoreFnType {
    if prefix.is_empty() {
        return ty;
    }
    move_quantifiers_to_front(CoreFnType::ConstrainedType {
        constraints: prefix.to_vec(),
        body: Box::new(ty),
    })
}
