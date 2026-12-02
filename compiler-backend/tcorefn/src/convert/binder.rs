use std::sync::Arc;

use checking::tree as checking_tree;
use smol_str::SmolStr;

use crate::ast::{Ann, Binder, Literal, NumberLiteral, SourceSpan};
use crate::convert::{ConvertContext, ConvertResult};
use crate::ps_string::PsString;
use crate::types::{ModuleName, Qualified};

pub fn convert_binder<Q>(
    context: &mut ConvertContext<'_, Q>,
    binder_id: checking_tree::BinderId,
) -> ConvertResult<Binder>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    let binder = &checked.tree[binder_id];
    let span = context.binder_span(binder_id);
    let expr_type = Some(context.simplify_type(binder.type_id)?);

    match &binder.kind {
        checking_tree::BinderKind::Typed { binder: inner, .. } => convert_binder(context, *inner),
        checking_tree::BinderKind::Wildcard => {
            Ok(Binder::NullBinder { ann: Ann::with_type(span, expr_type) })
        }
        checking_tree::BinderKind::Variable => {
            let ident = context.checked_binder_ident(binder_id);
            Ok(Binder::VarBinder { ann: Ann::with_type(span, expr_type), identifier: ident })
        }
        checking_tree::BinderKind::Named { name, binder: inner } => {
            let ident = context.named_binder_ident(binder_id, SmolStr::clone(name));
            let converted_inner = convert_binder(context, *inner)?;
            Ok(Binder::NamedBinder {
                ann: Ann::with_type(span, expr_type),
                identifier: ident,
                binder: Box::new(converted_inner),
            })
        }
        checking_tree::BinderKind::Integer { value } => Ok(Binder::LiteralBinder {
            ann: Ann::with_type(span, expr_type),
            literal: Literal::Int(i64::from(*value)),
        }),
        checking_tree::BinderKind::Number { negative, value } => {
            let cleaned = value.replace('_', "");
            let parsed = cleaned.parse::<f64>().unwrap_or(0.0);
            let number = if *negative { -parsed } else { parsed };
            Ok(Binder::LiteralBinder {
                ann: Ann::with_type(span, expr_type),
                literal: Literal::Number(NumberLiteral(number)),
            })
        }
        checking_tree::BinderKind::String { value } => Ok(Binder::LiteralBinder {
            ann: Ann::with_type(span, expr_type),
            literal: Literal::String(PsString::from_code_units(value.as_utf16().to_vec())),
        }),
        checking_tree::BinderKind::Char { value } => Ok(Binder::LiteralBinder {
            ann: Ann::with_type(span, expr_type),
            literal: Literal::Char(*value),
        }),
        checking_tree::BinderKind::Boolean { value } => Ok(Binder::LiteralBinder {
            ann: Ann::with_type(span, expr_type),
            literal: Literal::Boolean(*value),
        }),
        checking_tree::BinderKind::Array { elements } => {
            let mut converted = Vec::with_capacity(elements.len());
            for &element in elements.iter() {
                converted.push(convert_binder(context, element)?);
            }
            Ok(Binder::LiteralBinder {
                ann: Ann::with_type(span, expr_type),
                literal: Literal::Array(converted),
            })
        }
        checking_tree::BinderKind::Record { fields } => {
            let mut converted = Vec::with_capacity(fields.len());
            for field in fields.iter() {
                match field {
                    checking_tree::RecordBinderField::Field { label, binder: field_binder } => {
                        let inner = convert_binder(context, *field_binder)?;
                        converted.push((PsString::from_utf8(label.as_str()), inner));
                    }
                    checking_tree::RecordBinderField::Pun { label } => {
                        let field_ty = expr_type.as_ref().and_then(|record_ty| {
                            context.simplifier.record_field_type(
                                record_ty,
                                &PsString::from_utf8(label.as_str()),
                            )
                        });
                        let ident = context.record_pun_binder_ident(binder_id, label);
                        converted.push((
                            PsString::from_utf8(label.as_str()),
                            Binder::VarBinder {
                                ann: Ann::with_type(span, field_ty),
                                identifier: ident,
                            },
                        ));
                    }
                }
            }
            Ok(Binder::LiteralBinder {
                ann: Ann::with_type(span, expr_type),
                literal: Literal::Object(converted),
            })
        }
        checking_tree::BinderKind::Constructor { resolution, arguments } => {
            let &(file_id, term_id) = resolution;
            let (type_name, ctor_name, meta) = context.constructor_info(file_id, term_id)?;
            let mod_name = context.module_name_of(file_id)?;
            context.record_referenced_module(file_id)?;
            let mod_parsed = ModuleName::parse(&mod_name);
            let mut converted = Vec::with_capacity(arguments.len());
            for &arg in arguments.iter() {
                converted.push(convert_binder(context, arg)?);
            }
            Ok(Binder::ConstructorBinder {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type,
                    meta: Some(meta),
                    usage: None,
                },
                type_name: Qualified::by_module(mod_parsed.clone(), type_name),
                constructor_name: Qualified::by_module(mod_parsed, ctor_name),
                binders: converted,
            })
        }
        checking_tree::BinderKind::Error => {
            Ok(Binder::NullBinder { ann: Ann::with_type(SourceSpan::empty(), expr_type) })
        }
    }
}
