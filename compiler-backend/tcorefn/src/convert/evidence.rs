use std::sync::Arc;

use checking::evidence::{
    Evidence, EvidenceId, EvidenceState, EvidenceVarId, ReflectableEvidence, ReflectableOrdering,
    SynthesizedEvidence,
};
use rustc_hash::FxHashSet;
use smol_str::SmolStr;

use crate::ast::{Ann, Expr, Literal, SourceSpan};
use crate::convert::{ConvertContext, ConvertResult};
use crate::meta::{ConstructorType, Meta};
use crate::ps_string::PsString;
use crate::types::{CoreFnType, ModuleName, Qualified};

pub fn convert_evidence_var<Q>(
    context: &mut ConvertContext<'_, Q>,
    variable: EvidenceVarId,
    constraint: Option<checking::TypeId>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    let mut visiting = FxHashSet::default();
    convert_evidence_var_inner(context, variable, constraint, span, &mut visiting)
}

fn convert_evidence_var_inner<Q>(
    context: &mut ConvertContext<'_, Q>,
    variable: EvidenceVarId,
    constraint: Option<checking::TypeId>,
    span: SourceSpan,
    visiting: &mut FxHashSet<EvidenceVarId>,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    if !visiting.insert(variable) {
        return Err(context.unsupported(format!("cyclic evidence variable {variable:?}")));
    }
    let state = context.checked.evidence[variable].state;
    let result = match state {
        EvidenceState::Solved(evidence_id) => {
            convert_evidence_id(context, evidence_id, constraint, span, visiting)
        }
        EvidenceState::Unsolved => {
            Err(context.unsupported(format!("unsolved evidence variable {variable:?}")))
        }
        EvidenceState::Error => {
            Err(context.unsupported(format!("error evidence variable {variable:?}")))
        }
    };
    visiting.remove(&variable);
    result
}

fn convert_evidence_id<Q>(
    context: &mut ConvertContext<'_, Q>,
    evidence_id: EvidenceId,
    constraint: Option<checking::TypeId>,
    span: SourceSpan,
    visiting: &mut FxHashSet<EvidenceVarId>,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    if let Some(ty) = constraint
        && is_empty_class(context, ty)?
    {
        return Ok(prim_undefined_expr(context, span));
    }

    let checked = Arc::clone(&context.checked);
    let dict_type = match constraint {
        Some(ty) => Some(context.simplify_type(ty)?),
        None => None,
    };

    match &checked.evidence[evidence_id] {
        Evidence::Variable(variable) => {
            convert_evidence_var_inner(context, *variable, constraint, span, visiting)
        }
        Evidence::Given(binder_id) => {
            let ident = context.evidence_binder_ident(*binder_id)?;
            Ok(Expr::Var { ann: Ann::with_type(span, dict_type), value: Qualified::local(ident) })
        }
        Evidence::Instance { origin, subgoals } => {
            let (file_id, ident, _) = context.instance_reference(*origin)?;
            let mod_name = context.module_name_of(file_id)?;
            context.record_referenced_module(file_id)?;

            let subgoal_count = subgoals.len();
            let head_ty = if subgoal_count == 0 { dict_type.clone() } else { None };
            let mut expr = Expr::Var {
                ann: Ann::with_type(span, head_ty),
                value: Qualified::by_module(ModuleName::parse(&mod_name), ident),
            };

            for (index, &subgoal) in subgoals.iter().enumerate() {
                let arg_expr = convert_evidence_var_inner(context, subgoal, None, span, visiting)?;
                let app_ty = if index + 1 == subgoal_count { dict_type.clone() } else { None };
                expr = Expr::App {
                    ann: Ann {
                        source_span: span,
                        comments: Vec::new(),
                        expr_type: app_ty,
                        meta: Some(Meta::IsSyntheticApp),
                        usage: None,
                    },
                    abstraction: Box::new(expr),
                    argument: Box::new(arg_expr),
                };
            }

            Ok(expr)
        }
        Evidence::Superclass { parent, superclass } => {
            let parent_expr = convert_evidence_id(context, *parent, None, span, visiting)?;
            let field_name = context.superclass_field_name(*superclass)?;
            let accessor = Expr::Accessor {
                ann: Ann::span(span),
                field_name: PsString::from_utf8(field_name.as_str()),
                expression: Box::new(parent_expr),
            };
            let undefined = prim_undefined_expr(context, span);
            Ok(Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: dict_type,
                    meta: Some(Meta::IsSyntheticApp),
                    usage: None,
                },
                abstraction: Box::new(accessor),
                argument: Box::new(undefined),
            })
        }
        Evidence::Trivial => Ok(prim_undefined_expr(context, span)),
        Evidence::Synthesized(synth) => convert_synthesized_evidence(context, synth, dict_type, span),
    }
}

fn is_empty_class<Q>(
    context: &ConvertContext<'_, Q>,
    constraint: checking::TypeId,
) -> ConvertResult<bool>
where
    Q: checking::ExternalQueries,
{
    let mut visiting = FxHashSet::default();
    is_empty_class_inner(context, constraint, &mut visiting)
}

fn is_empty_class_inner<Q>(
    context: &ConvertContext<'_, Q>,
    constraint: checking::TypeId,
    visiting: &mut FxHashSet<(files::FileId, indexing::TypeItemId)>,
) -> ConvertResult<bool>
where
    Q: checking::ExternalQueries,
{
    let Some((class_file_id, class_type_id, _)) =
        context.simplifier.decompose_constraint_head(constraint)?
    else {
        return Ok(false);
    };
    if !visiting.insert((class_file_id, class_type_id)) {
        return Ok(true);
    }
    let class_checked = context.simplifier.checked_module(class_file_id)?;
    let Some(decl_id) = class_checked.tree.lookup_type_declaration(class_type_id) else {
        let mod_name = context.module_name_of(class_file_id)?;
        return Ok(matches!(
            mod_name.as_str(),
            "Prim"
                | "Prim.Coerce"
                | "Prim.Row"
                | "Prim.RowList"
                | "Prim.Symbol"
                | "Prim.Int"
                | "Prim.TypeError"
        ));
    };
    let checking::tree::TypeDeclarationKind::Class(class_decl) =
        &class_checked.tree[decl_id].declaration
    else {
        return Ok(false);
    };
    if !class_decl.members.is_empty() {
        return Ok(false);
    }
    for superclass in class_decl.superclasses.iter() {
        if !is_empty_class_inner(context, superclass.constraint, visiting)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn prim_undefined_expr<Q>(context: &mut ConvertContext<'_, Q>, span: SourceSpan) -> Expr
where
    Q: checking::ExternalQueries,
{
    context.record_referenced_module_name(SmolStr::new("Prim"));
    Expr::Var {
        ann: Ann::span(span),
        value: Qualified::by_module(ModuleName::parse("Prim"), SmolStr::new("undefined")),
    }
}

fn convert_synthesized_evidence<Q>(
    context: &mut ConvertContext<'_, Q>,
    synth: &SynthesizedEvidence,
    dict_type: Option<CoreFnType>,
    span: SourceSpan,
) -> ConvertResult<Expr>
where
    Q: checking::ExternalQueries,
{
    match synth {
        SynthesizedEvidence::IsSymbol(symbol) => {
            context.record_referenced_module_name(SmolStr::new("Data.Symbol"));
            let sym_ps = PsString::from_code_units(symbol.as_utf16().to_vec());
            let reflect_fn = Expr::Abs {
                ann: Ann::span(span),
                argument: SmolStr::new("$__unused"),
                body: Box::new(Expr::Literal {
                    ann: Ann::span(span),
                    value: Literal::String(sym_ps),
                }),
            };
            let obj = Expr::Literal {
                ann: Ann::span(span),
                value: Literal::Object(vec![(PsString::from("reflectSymbol"), reflect_fn)]),
            };
            let dict_ctor = Expr::Var {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: None,
                    meta: Some(Meta::IsNewtype),
                    usage: None,
                },
                value: Qualified::by_module(
                    ModuleName::parse("Data.Symbol"),
                    SmolStr::new("IsSymbol$Dict"),
                ),
            };
            Ok(Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: dict_type,
                    meta: Some(Meta::IsSyntheticApp),
                    usage: None,
                },
                abstraction: Box::new(dict_ctor),
                argument: Box::new(obj),
            })
        }
        SynthesizedEvidence::Reflectable(reflectable) => {
            context.record_referenced_module_name(SmolStr::new("Data.Reflectable"));
            let value_expr = match reflectable {
                ReflectableEvidence::Integer(value) => Expr::Literal {
                    ann: Ann::span(span),
                    value: Literal::Int(i64::from(*value)),
                },
                ReflectableEvidence::String(value) => Expr::Literal {
                    ann: Ann::span(span),
                    value: Literal::String(PsString::from_code_units(value.as_utf16().to_vec())),
                },
                ReflectableEvidence::Boolean(value) => Expr::Literal {
                    ann: Ann::span(span),
                    value: Literal::Boolean(*value),
                },
                ReflectableEvidence::Ordering(ordering) => {
                    context.record_referenced_module_name(SmolStr::new("Data.Ordering"));
                    let ctor_name = match ordering {
                        ReflectableOrdering::Less => SmolStr::new("LT"),
                        ReflectableOrdering::Equal => SmolStr::new("EQ"),
                        ReflectableOrdering::Greater => SmolStr::new("GT"),
                    };
                    Expr::Var {
                        ann: Ann {
                            source_span: span,
                            comments: Vec::new(),
                            expr_type: None,
                            meta: Some(Meta::IsConstructor {
                                constructor_type: ConstructorType::SumType,
                                identifiers: Vec::new(),
                            }),
                            usage: None,
                        },
                        value: Qualified::by_module(
                            ModuleName::parse("Data.Ordering"),
                            ctor_name,
                        ),
                    }
                }
            };
            let reflect_fn = Expr::Abs {
                ann: Ann::span(span),
                argument: SmolStr::new("$__unused"),
                body: Box::new(value_expr),
            };
            let obj = Expr::Literal {
                ann: Ann::span(span),
                value: Literal::Object(vec![(PsString::from("reflectType"), reflect_fn)]),
            };
            let dict_ctor = Expr::Var {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: None,
                    meta: Some(Meta::IsNewtype),
                    usage: None,
                },
                value: Qualified::by_module(
                    ModuleName::parse("Data.Reflectable"),
                    SmolStr::new("Reflectable$Dict"),
                ),
            };
            Ok(Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: dict_type,
                    meta: Some(Meta::IsSyntheticApp),
                    usage: None,
                },
                abstraction: Box::new(dict_ctor),
                argument: Box::new(obj),
            })
        }
        SynthesizedEvidence::Service(role) => {
            Err(context.unsupported(format!("Iris service evidence is unsupported in CoreFn: {role}")))
        }
    }
}
