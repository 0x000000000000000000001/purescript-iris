use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use checking::core::Name;
use checking::evidence::Evidence;
use checking::tree as checking_tree;
use files::FileId;
use indexing::{
    DeriveItemId, IndexedTermItemKind, IndexedTypeItemKind, InstanceItemId, TermItemId, TypeItemId,
};
use rustc_hash::FxHashSet;
use smol_str::{SmolStr, format_smolstr};
use syntax::ast::AstNode;

use crate::ast::{
    Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, ClassDecl, ClassMethod, Comment,
    DataConstructor, DataDecl, Expr, ForeignImport, Literal, ModuleImport, SourceSpan,
};
use crate::convert::evidence::convert_evidence_var;
use crate::convert::expr::{convert_value_declaration, mk_field_names};
use crate::convert::{ConvertContext, ConvertResult};
use crate::meta::Meta;
use crate::ps_string::PsString;
use crate::simplify_type::TypeSimplifier;
use crate::types::{ConstraintType, CoreFnType, ModuleName, Qualified, RowFieldType};

pub fn collect_data_decls<Q>(context: &ConvertContext<'_, Q>) -> ConvertResult<Vec<DataDecl>>
where
    Q: checking::ExternalQueries,
{
    let mut data_decls = Vec::new();
    for (type_id, item) in context.indexed.items.iter_types() {
        let IndexedTypeItemKind::Data { constructors, .. } = &item.kind else {
            continue;
        };
        let Some(name) = item.name.clone() else {
            continue;
        };
        let mut type_vars = Vec::new();
        let mut unscoped = FxHashSet::default();
        if let Some(decl_id) = context.checked.tree.lookup_type_declaration(type_id) {
            if let checking_tree::TypeDeclarationKind::Data(data_decl) =
                &context.checked.tree[decl_id].declaration
            {
                for &binder_id in data_decl.parameters.iter() {
                    let binder = context.queries.lookup_forall_binder(binder_id);
                    unscoped.insert(binder.name);
                    type_vars.push(context.simplifier.render_unscoped_name(binder.name)?);
                }
            }
        }

        let mut ctors = Vec::with_capacity(constructors.len());
        for &ctor_term_id in constructors {
            let Some(ctor_name) = context.indexed.items[ctor_term_id].name.clone() else {
                continue;
            };
            let mut fields = Vec::new();
            if let Some(term_decl_id) = context.checked.tree.lookup_term(ctor_term_id) {
                if let checking_tree::TermDeclarationKind::Constructor(ctor_decl) =
                    &context.checked.tree[term_decl_id].kind
                {
                    for &arg_ty in ctor_decl.arguments.iter() {
                        fields.push(context.simplifier.simplify_with_unscoped(arg_ty, &unscoped)?);
                    }
                }
            }
            ctors.push(DataConstructor { name: ctor_name, fields });
        }
        data_decls.push(DataDecl { name, type_vars, constructors: ctors });
    }
    Ok(data_decls)
}

pub fn collect_class_decls<Q>(context: &ConvertContext<'_, Q>) -> ConvertResult<Vec<ClassDecl>>
where
    Q: checking::ExternalQueries,
{
    let mut class_decls = Vec::new();
    for (type_id, item) in context.indexed.items.iter_types() {
        let IndexedTypeItemKind::Class { .. } = &item.kind else {
            continue;
        };
        let Some(name) = item.name.clone() else {
            continue;
        };
        let Some(decl_id) = context.checked.tree.lookup_type_declaration(type_id) else {
            continue;
        };
        let checking_tree::TypeDeclarationKind::Class(class_decl) =
            &context.checked.tree[decl_id].declaration
        else {
            continue;
        };

        let mut type_vars = Vec::with_capacity(class_decl.type_parameters.len());
        let mut unscoped: FxHashSet<Name> = FxHashSet::default();
        for &binder_id in class_decl.type_parameters.iter() {
            let binder = context.queries.lookup_forall_binder(binder_id);
            unscoped.insert(binder.name);
            type_vars.push(context.simplifier.render_unscoped_name(binder.name)?);
        }

        let mut superclasses = Vec::with_capacity(class_decl.superclasses.len());
        for sc in class_decl.superclasses.iter() {
            if let Some(constraint) =
                context.simplifier.simplify_constraint_with_unscoped(sc.constraint, &unscoped)?
            {
                superclasses.push(constraint);
            }
        }

        let mut methods = Vec::with_capacity(class_decl.members.len());
        for member in class_decl.members.iter() {
            let method_name = context.indexed.items[member.source]
                .name
                .clone()
                .unwrap_or_else(|| format_smolstr!("member{}", member.source.into_raw().into_u32()));
            let method_type =
                context.simplifier.simplify_with_unscoped(member.field_type, &unscoped)?;
            methods.push(ClassMethod { name: method_name, method_type });
        }

        class_decls.push(ClassDecl { name, type_vars, superclasses, methods });
    }
    Ok(class_decls)
}

pub fn collect_foreign<Q>(context: &ConvertContext<'_, Q>) -> ConvertResult<Vec<ForeignImport>>
where
    Q: checking::ExternalQueries,
{
    let mut foreigns = Vec::new();
    let mut seen = BTreeSet::new();
    for (term_id, item) in context.indexed.items.iter_terms() {
        let IndexedTermItemKind::Foreign { .. } = &item.kind else {
            continue;
        };
        let Some(name) = item.name.clone() else {
            continue;
        };
        if !seen.insert(SmolStr::clone(&name)) {
            continue;
        }
        let span = context.term_item_span(term_id);
        let expr_type = context
            .checked
            .lookup_term_item_type(term_id)
            .map(|ty| context.simplify_type(ty))
            .transpose()?;
        foreigns.push(ForeignImport {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type,
                meta: Some(Meta::IsForeign),
                usage: None,
            },
            identifier: name,
        });
    }
    Ok(foreigns)
}

pub fn collect_decls<Q>(context: &mut ConvertContext<'_, Q>) -> ConvertResult<Vec<Bind>>
where
    Q: checking::ExternalQueries,
{
    let mut decls = Vec::new();

    let type_ids: Vec<TypeItemId> =
        context.indexed.items.iter_types().map(|(id, _)| id).collect();
    for type_id in type_ids {
        let kind = match &context.indexed.items[type_id].kind {
            IndexedTypeItemKind::Data { constructors, .. } => Some((false, constructors.clone())),
            IndexedTypeItemKind::Newtype { constructors, .. } => Some((true, constructors.clone())),
            IndexedTypeItemKind::Class { .. } => {
                if let Some(bind) = build_class_dict_constructor(context, type_id)? {
                    decls.push(bind);
                }
                None
            }
            _ => None,
        };
        if let Some((is_newtype, constructors)) = kind {
            let type_name = context.indexed.items[type_id]
                .name
                .clone()
                .unwrap_or_else(|| SmolStr::new("UnknownType"));
            for ctor_term_id in constructors {
                if let Some(bind) =
                    build_constructor_decl(context, &type_name, is_newtype, ctor_term_id)?
                {
                    decls.push(bind);
                }
            }
        }
    }

    let term_sccs = context.grouped.term_scc.clone();
    for scc in &term_sccs {
        if scc.is_recursive() {
            let mut rec_binds = Vec::new();
            for &term_id in scc.as_slice() {
                if let Some(binding) = build_term_binding(context, term_id)? {
                    rec_binds.push(binding);
                }
            }
            if !rec_binds.is_empty() {
                decls.push(Bind::Rec(rec_binds));
            }
        } else {
            for &term_id in scc.as_slice() {
                if let Some(binding) = build_term_binding(context, term_id)? {
                    decls.push(Bind::NonRec(binding));
                }
            }
        }
    }

    let class_members: Vec<TermItemId> = context
        .indexed
        .items
        .iter_terms()
        .filter_map(|(id, item)| {
            matches!(item.kind, IndexedTermItemKind::ClassMember { .. }).then_some(id)
        })
        .collect();
    for term_id in class_members {
        if let Some(binding) = build_class_member_accessor(context, term_id)? {
            decls.push(Bind::NonRec(binding));
        }
    }

    let instance_items: Vec<InstanceItemId> =
        context.indexed.items.iter_instances().map(|(id, _)| id).collect();
    for instance_id in instance_items {
        if let Some(binding) = build_instance_binding(context, instance_id)? {
            decls.push(Bind::NonRec(binding));
        }
    }

    let derive_items: Vec<DeriveItemId> =
        context.indexed.items.iter_derives().map(|(id, _)| id).collect();
    for derive_id in derive_items {
        if let Some(binding) = build_derive_binding(context, derive_id)? {
            decls.push(Bind::NonRec(binding));
        }
    }

    Ok(decls)
}

fn build_constructor_decl<Q>(
    context: &ConvertContext<'_, Q>,
    type_name: &SmolStr,
    is_newtype: bool,
    ctor_term_id: TermItemId,
) -> ConvertResult<Option<Bind>>
where
    Q: checking::ExternalQueries,
{
    let Some(ctor_name) = context.indexed.items[ctor_term_id].name.clone() else {
        return Ok(None);
    };
    let span = context.term_item_span(ctor_term_id);
    let ctor_ty = context
        .checked
        .lookup_term_item_type(ctor_term_id)
        .map(|ty| context.simplify_type(ty))
        .transpose()?;

    if is_newtype {
        let body = Expr::Abs {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type: ctor_ty.clone(),
                meta: Some(Meta::IsNewtype),
                usage: None,
            },
            argument: SmolStr::new("x"),
            body: Box::new(Expr::Var {
                ann: Ann::span(span),
                value: Qualified::local(SmolStr::new("x")),
            }),
        };
        return Ok(Some(Bind::NonRec(Binding {
            ann: Ann::with_type(span, ctor_ty),
            identifier: ctor_name,
            expression: body,
        })));
    }

    let arity = context
        .checked
        .tree
        .lookup_term(ctor_term_id)
        .and_then(|decl_id| match &context.checked.tree[decl_id].kind {
            checking_tree::TermDeclarationKind::Constructor(ctor) => Some(ctor.arguments.len()),
            _ => None,
        })
        .unwrap_or(0);
    let fields = mk_field_names(arity);
    let expr = Expr::Constructor {
        ann: Ann::with_type(span, ctor_ty.clone()),
        type_name: SmolStr::clone(type_name),
        constructor_name: SmolStr::clone(&ctor_name),
        fields,
    };
    Ok(Some(Bind::NonRec(Binding {
        ann: Ann::with_type(span, ctor_ty),
        identifier: ctor_name,
        expression: expr,
    })))
}

fn build_class_dict_constructor<Q>(
    context: &ConvertContext<'_, Q>,
    type_id: TypeItemId,
) -> ConvertResult<Option<Bind>>
where
    Q: checking::ExternalQueries,
{
    let Some(class_name) = context.indexed.items[type_id].name.clone() else {
        return Ok(None);
    };
    let Some(decl_id) = context.checked.tree.lookup_type_declaration(type_id) else {
        return Ok(None);
    };
    let checking_tree::TypeDeclarationKind::Class(class_decl) =
        &context.checked.tree[decl_id].declaration
    else {
        return Ok(None);
    };

    let span = context.type_item_span(type_id);
    let dict_name = format_smolstr!("{class_name}$Dict");
    let dict_ty = build_class_dict_ctor_type(context, &class_name, class_decl)?;

    let body = Expr::Abs {
        ann: Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: Some(dict_ty.clone()),
            meta: Some(Meta::IsNewtype),
            usage: None,
        },
        argument: SmolStr::new("x"),
        body: Box::new(Expr::Var {
            ann: Ann::span(span),
            value: Qualified::local(SmolStr::new("x")),
        }),
    };

    Ok(Some(Bind::NonRec(Binding {
        ann: Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: Some(dict_ty),
            meta: Some(Meta::IsTypeClassConstructor),
            usage: None,
        },
        identifier: dict_name,
        expression: body,
    })))
}

fn build_class_dict_ctor_type<Q>(
    context: &ConvertContext<'_, Q>,
    class_name: &SmolStr,
    class_decl: &checking_tree::ClassDeclaration,
) -> ConvertResult<CoreFnType>
where
    Q: checking::ExternalQueries,
{
    let mut vars = Vec::with_capacity(class_decl.type_parameters.len());
    let mut var_types = Vec::with_capacity(class_decl.type_parameters.len());
    for &binder_id in class_decl.type_parameters.iter() {
        let binder = context.queries.lookup_forall_binder(binder_id);
        let name = context.simplifier.render_rigid_name(binder.name)?;
        var_types.push(CoreFnType::TypeVar(SmolStr::clone(&name)));
        vars.push(name);
    }

    let mut row_fields = Vec::new();
    for member in class_decl.members.iter() {
        let member_name = context.indexed.items[member.source]
            .name
            .clone()
            .unwrap_or_else(|| format_smolstr!("member{}", member.source.into_raw().into_u32()));
        let field_ty = context.simplify_type(member.field_type)?;
        row_fields.push(RowFieldType {
            label: PsString::from_utf8(member_name.as_str()),
            field_type: field_ty,
        });
    }
    for (idx, sc) in class_decl.superclasses.iter().enumerate() {
        if let Some(ConstraintType { class_name: sc_fqn, args }) =
            context.simplifier.simplify_constraint(sc.constraint)?
        {
            let sc_label = format_smolstr!("{}{idx}", sc_fqn.identifier);
            let sc_adt = CoreFnType::Adt { fqn: sc_fqn, args };
            let thunk_ty = CoreFnType::Func {
                args: vec![CoreFnType::Record(Box::new(CoreFnType::Row {
                    fields: Vec::new(),
                    tail: None,
                }))],
                ret: Box::new(sc_adt),
            };
            row_fields.push(RowFieldType {
                label: PsString::from_utf8(sc_label.as_str()),
                field_type: thunk_ty,
            });
        }
    }

    let record_ty = CoreFnType::Record(Box::new(CoreFnType::Row {
        fields: row_fields,
        tail: None,
    }));
    let class_adt = CoreFnType::Adt {
        fqn: Qualified::by_module(
            ModuleName::parse(&context.module_name),
            SmolStr::clone(class_name),
        ),
        args: var_types,
    };
    let func_ty = CoreFnType::Func { args: vec![record_ty], ret: Box::new(class_adt) };

    if vars.is_empty() {
        Ok(func_ty)
    } else {
        Ok(CoreFnType::ForAll { vars, body: Box::new(func_ty) })
    }
}

fn build_class_member_accessor<Q>(
    context: &mut ConvertContext<'_, Q>,
    term_id: TermItemId,
) -> ConvertResult<Option<Binding>>
where
    Q: checking::ExternalQueries,
{
    let IndexedTermItemKind::ClassMember { parent, .. } = context.indexed.items[term_id].kind else {
        return Ok(None);
    };
    let Some(member_name) = context.indexed.items[term_id].name.clone() else {
        return Ok(None);
    };
    let Some(class_name) = context.indexed.items[parent].name.clone() else {
        return Ok(None);
    };
    let span = context.term_item_span(term_id);
    let sig_ty = context
        .checked
        .lookup_term_item_type(term_id)
        .map(|ty| context.simplify_type(ty))
        .transpose()?;

    let (field_ty, dict_adt_ty) = match context.checked.tree.lookup_type_declaration(parent) {
        Some(decl_id) => match &context.checked.tree[decl_id].declaration {
            checking_tree::TypeDeclarationKind::Class(class_decl) => {
                let mut var_types = Vec::with_capacity(class_decl.type_parameters.len());
                for &binder_id in class_decl.type_parameters.iter() {
                    let binder = context.queries.lookup_forall_binder(binder_id);
                    let name = context.simplifier.render_rigid_name(binder.name)?;
                    var_types.push(CoreFnType::TypeVar(name));
                }
                let adt = CoreFnType::Adt {
                    fqn: Qualified::by_module(
                        ModuleName::parse(&context.module_name),
                        SmolStr::clone(&class_name),
                    ),
                    args: var_types,
                };
                let fty = class_decl
                    .members
                    .iter()
                    .find(|m| m.source == term_id)
                    .map(|m| context.simplify_type(m.field_type))
                    .transpose()?;
                (fty, Some(adt))
            }
            _ => (None, None),
        },
        None => (None, None),
    };

    let dict_ctor_name = format_smolstr!("{class_name}$Dict");
    let cur_mod = ModuleName::parse(&context.module_name);
    let dict_ctor_qual = Qualified::by_module(cur_mod, dict_ctor_name);

    let accessor_expr = Expr::Accessor {
        ann: Ann::with_type(span, field_ty),
        field_name: PsString::from_utf8(member_name.as_str()),
        expression: Box::new(Expr::Var {
            ann: Ann::with_type(span, dict_adt_ty),
            value: Qualified::local(SmolStr::new("v")),
        }),
    };

    let case_expr = Expr::Case {
        ann: Ann::span(span),
        expressions: vec![Expr::Var {
            ann: Ann::span(span),
            value: Qualified::local(SmolStr::new("dict")),
        }],
        alternatives: vec![CaseAlternative {
            binders: vec![Binder::ConstructorBinder {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: None,
                    meta: Some(Meta::IsNewtype),
                    usage: None,
                },
                type_name: dict_ctor_qual.clone(),
                constructor_name: dict_ctor_qual,
                binders: vec![Binder::VarBinder {
                    ann: Ann::span(span),
                    identifier: SmolStr::new("v"),
                }],
            }],
            result: CaseResult::Unguarded(accessor_expr),
        }],
    };

    let abs_expr = Expr::Abs {
        ann: Ann::with_type(span, sig_ty.clone()),
        argument: SmolStr::new("dict"),
        body: Box::new(case_expr),
    };

    Ok(Some(Binding {
        ann: Ann::with_type(span, sig_ty),
        identifier: member_name,
        expression: abs_expr,
    }))
}

fn build_term_binding<Q>(
    context: &mut ConvertContext<'_, Q>,
    term_id: TermItemId,
) -> ConvertResult<Option<Binding>>
where
    Q: checking::ExternalQueries,
{
    let indexed = Arc::clone(&context.indexed);
    let item = &indexed.items[term_id];
    if !matches!(item.kind, IndexedTermItemKind::Value { .. }) {
        return Ok(None);
    }
    let Some(name) = item.name.clone() else {
        return Ok(None);
    };
    let checked = Arc::clone(&context.checked);
    let Some(decl_id) = checked.tree.lookup_term(term_id) else {
        return Ok(None);
    };
    let decl = &checked.tree[decl_id];
    let checking_tree::TermDeclarationKind::Value(value) = &decl.kind else {
        return Ok(None);
    };
    let span = context.term_item_span(term_id);
    let decl_ty = context.simplify_type(decl.type_id)?;
    let expr = convert_value_declaration(context, decl.type_id, value, span)?;
    Ok(Some(Binding {
        ann: Ann::with_type(span, Some(decl_ty)),
        identifier: name,
        expression: expr,
    }))
}

fn build_instance_binding<Q>(
    context: &mut ConvertContext<'_, Q>,
    instance_id: InstanceItemId,
) -> ConvertResult<Option<Binding>>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    let Some(decl_id) = checked.tree.lookup_instance(instance_id) else {
        return Ok(None);
    };
    let indexed_inst = &context.indexed.items[instance_id];
    let origin = checking::evidence::InstanceCandidateOrigin::Instance(
        context.file_id,
        indexed_inst.id,
    );
    let ident = context.instance_name(origin)?;
    let span = context.instance_span(indexed_inst.id);
    build_instance_decl_binding(context, decl_id, ident, span)
}

fn build_derive_binding<Q>(
    context: &mut ConvertContext<'_, Q>,
    derive_id: DeriveItemId,
) -> ConvertResult<Option<Binding>>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    let Some(decl_id) = checked.tree.lookup_derive(derive_id) else {
        return Ok(None);
    };
    let indexed_derive = &context.indexed.items[derive_id];
    let origin = checking::evidence::InstanceCandidateOrigin::Derive(
        context.file_id,
        indexed_derive.id,
    );
    let ident = context.instance_name(origin)?;
    let span = context.derive_span(indexed_derive.id);
    build_instance_decl_binding(context, decl_id, ident, span)
}

fn build_class_dict_ctor_type_for<Q>(
    context: &ConvertContext<'_, Q>,
    class_file_id: FileId,
    class_type_id: TypeItemId,
) -> ConvertResult<Option<CoreFnType>>
where
    Q: checking::ExternalQueries,
{
    let class_indexed = context.simplifier.indexed_module(class_file_id)?;
    let Some(class_name) = class_indexed.items[class_type_id].name.clone() else {
        return Ok(None);
    };
    let class_checked = context.simplifier.checked_module(class_file_id)?;
    let Some(decl_id) = class_checked.tree.lookup_type_declaration(class_type_id) else {
        return Ok(None);
    };
    let checking_tree::TypeDeclarationKind::Class(class_decl) =
        &class_checked.tree[decl_id].declaration
    else {
        return Ok(None);
    };
    let class_mod_name = context.module_name_of(class_file_id)?;

    let mut vars = Vec::with_capacity(class_decl.type_parameters.len());
    let mut var_types = Vec::with_capacity(class_decl.type_parameters.len());
    for &binder_id in class_decl.type_parameters.iter() {
        let binder = context.queries.lookup_forall_binder(binder_id);
        let name = context.simplifier.render_rigid_name(binder.name)?;
        var_types.push(CoreFnType::TypeVar(SmolStr::clone(&name)));
        vars.push(name);
    }

    let mut row_fields = Vec::new();
    for member in class_decl.members.iter() {
        let member_name = class_indexed.items[member.source]
            .name
            .clone()
            .unwrap_or_else(|| format_smolstr!("member{}", member.source.into_raw().into_u32()));
        let field_ty = context.simplify_type(member.field_type)?;
        row_fields.push(RowFieldType {
            label: PsString::from_utf8(member_name.as_str()),
            field_type: field_ty,
        });
    }
    for (idx, sc) in class_decl.superclasses.iter().enumerate() {
        if let Some(ConstraintType { class_name: sc_fqn, args }) =
            context.simplifier.simplify_constraint(sc.constraint)?
        {
            let sc_label = format_smolstr!("{}{idx}", sc_fqn.identifier);
            let sc_adt = CoreFnType::Adt { fqn: sc_fqn, args };
            let thunk_ty = CoreFnType::Func {
                args: vec![CoreFnType::Record(Box::new(CoreFnType::Row {
                    fields: Vec::new(),
                    tail: None,
                }))],
                ret: Box::new(sc_adt),
            };
            row_fields.push(RowFieldType {
                label: PsString::from_utf8(sc_label.as_str()),
                field_type: thunk_ty,
            });
        }
    }

    let record_ty = CoreFnType::Record(Box::new(CoreFnType::Row {
        fields: row_fields,
        tail: None,
    }));
    let class_adt = CoreFnType::Adt {
        fqn: Qualified::by_module(ModuleName::parse(&class_mod_name), class_name),
        args: var_types,
    };
    let func_ty = CoreFnType::Func { args: vec![record_ty], ret: Box::new(class_adt) };

    if vars.is_empty() {
        Ok(Some(func_ty))
    } else {
        Ok(Some(CoreFnType::ForAll { vars, body: Box::new(func_ty) }))
    }
}

fn extract_instance_head_args(mut ty: &CoreFnType) -> Option<Vec<CoreFnType>> {
    loop {
        match ty {
            CoreFnType::ForAll { body, .. } | CoreFnType::ConstrainedType { body, .. } => {
                ty = body;
            }
            CoreFnType::Adt { args, .. } => return Some(args.clone()),
            _ => return None,
        }
    }
}

fn instance_head_type_args<Q>(
    context: &ConvertContext<'_, Q>,
    mut type_id: checking::TypeId,
) -> ConvertResult<Vec<CoreFnType>>
where
    Q: checking::ExternalQueries,
{
    loop {
        match *context.queries.lookup_type(type_id) {
            checking::Type::Forall(_, body)
            | checking::Type::Constrained(_, body)
            | checking::Type::Kinded(body, _)
            | checking::Type::ConstraintOrigin(body, _) => {
                type_id = body;
            }
            _ => break,
        }
    }
    let Some((_, _, arg_ids)) = context.simplifier.decompose_constraint_head(type_id)? else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(arg_ids.len());
    for arg_id in arg_ids {
        out.push(context.simplify_type(arg_id)?);
    }
    Ok(out)
}

fn substitute_corefn_type(
    ty: &CoreFnType,
    var: &SmolStr,
    replacement: &CoreFnType,
) -> CoreFnType {
    match ty {
        CoreFnType::Int
        | CoreFnType::Number
        | CoreFnType::String
        | CoreFnType::Boolean
        | CoreFnType::Char
        | CoreFnType::Unit
        | CoreFnType::Any
        | CoreFnType::TypeLevelString(_) => ty.clone(),
        CoreFnType::TypeVar(name) => {
            if name == var {
                replacement.clone()
            } else {
                ty.clone()
            }
        }
        CoreFnType::Array(elem) => {
            CoreFnType::Array(Box::new(substitute_corefn_type(elem, var, replacement)))
        }
        CoreFnType::Adt { fqn, args } => CoreFnType::Adt {
            fqn: fqn.clone(),
            args: args.iter().map(|a| substitute_corefn_type(a, var, replacement)).collect(),
        },
        CoreFnType::TypeApp { constructor, args } => {
            let new_ctor = substitute_corefn_type(constructor, var, replacement);
            let new_args: Vec<CoreFnType> =
                args.iter().map(|a| substitute_corefn_type(a, var, replacement)).collect();
            match new_ctor {
                CoreFnType::Adt { fqn, args: mut existing } => {
                    existing.extend(new_args);
                    CoreFnType::Adt { fqn, args: existing }
                }
                other => CoreFnType::TypeApp { constructor: Box::new(other), args: new_args },
            }
        }
        CoreFnType::Func { args, ret } => CoreFnType::Func {
            args: args.iter().map(|a| substitute_corefn_type(a, var, replacement)).collect(),
            ret: Box::new(substitute_corefn_type(ret, var, replacement)),
        },
        CoreFnType::Row { fields, tail } => CoreFnType::Row {
            fields: fields
                .iter()
                .map(|f| RowFieldType {
                    label: f.label.clone(),
                    field_type: substitute_corefn_type(&f.field_type, var, replacement),
                })
                .collect(),
            tail: tail.as_ref().map(|t| Box::new(substitute_corefn_type(t, var, replacement))),
        },
        CoreFnType::Record(row) => {
            CoreFnType::Record(Box::new(substitute_corefn_type(row, var, replacement)))
        }
        CoreFnType::ForAll { vars, body } => {
            if vars.contains(var) {
                ty.clone()
            } else {
                CoreFnType::ForAll {
                    vars: vars.clone(),
                    body: Box::new(substitute_corefn_type(body, var, replacement)),
                }
            }
        }
        CoreFnType::ConstrainedType { constraints, body } => CoreFnType::ConstrainedType {
            constraints: constraints
                .iter()
                .map(|c| ConstraintType {
                    class_name: c.class_name.clone(),
                    args: c
                        .args
                        .iter()
                        .map(|a| substitute_corefn_type(a, var, replacement))
                        .collect(),
                })
                .collect(),
            body: Box::new(substitute_corefn_type(body, var, replacement)),
        },
    }
}

fn instantiate_one_forall(ty: &CoreFnType, arg: &CoreFnType) -> Option<CoreFnType> {
    let CoreFnType::ForAll { vars, body } = ty else {
        return None;
    };
    let (first, rest) = vars.split_first()?;
    let substituted = substitute_corefn_type(body, first, arg);
    if rest.is_empty() {
        Some(substituted)
    } else {
        Some(CoreFnType::ForAll { vars: rest.to_vec(), body: Box::new(substituted) })
    }
}

fn build_instance_decl_binding<Q>(
    context: &mut ConvertContext<'_, Q>,
    decl_id: checking_tree::TermDeclarationId,
    ident: SmolStr,
    span: SourceSpan,
) -> ConvertResult<Option<Binding>>
where
    Q: checking::ExternalQueries,
{
    let checked = Arc::clone(&context.checked);
    let decl = &checked.tree[decl_id];
    let checking_tree::TermDeclarationKind::Instance(instance) = &decl.kind else {
        return Ok(None);
    };
    let decl_ty = context.simplify_type(decl.type_id)?;
    let body_ty = context.simplify_instance_body_type(decl.type_id, &instance.rigid_parameters)?;

    let mut given_params = Vec::with_capacity(instance.evidences.len());
    for ev in instance.evidences.iter() {
        let Evidence::Given(binder_id) = ev.evidence else {
            return Err(context.unsupported("invalid non-given instance prerequisite".to_owned()));
        };
        let param_ident = context.evidence_binder_ident(binder_id)?;
        given_params.push(param_ident);
    }

    let (class_file_id, class_type_id) = instance.class;
    let class_mod_name = context.module_name_of(class_file_id)?;
    let class_indexed = context.simplifier.indexed_module(class_file_id)?;
    let class_name = class_indexed.items[class_type_id]
        .name
        .clone()
        .unwrap_or_else(|| SmolStr::new("UnknownClass"));

    let mut body = match &instance.implementation {
        checking_tree::InstanceImplementation::Delegate { constraint, evidence } => {
            convert_evidence_var(context, *evidence, Some(*constraint), span)?
        }
        checking_tree::InstanceImplementation::Members(members) => {
            context.record_referenced_module(class_file_id)?;

            let mut fields = Vec::new();
            let mut row_fields = Vec::new();
            for member in members.iter() {
                let (m_file, m_term) = member.resolution;
                let m_indexed = context.simplifier.indexed_module(m_file)?;
                let m_name = m_indexed.items[m_term]
                    .name
                    .clone()
                    .unwrap_or_else(|| format_smolstr!("member{}", m_term.into_raw().into_u32()));
                let value = checking_tree::ValueDeclaration {
                    abstractions: Arc::clone(&member.abstractions),
                    equations: Arc::clone(&member.equations),
                };
                let expr =
                    convert_value_declaration(context, member.implementation_type, &value, span)?;
                let field_ty = context.simplify_type(member.implementation_type)?;
                let ps_label = PsString::from_utf8(m_name.as_str());
                row_fields.push(RowFieldType { label: ps_label.clone(), field_type: field_ty });
                fields.push((ps_label, expr));
            }

            for sc in instance.superclasses.iter() {
                let sc_label = context.superclass_field_name(sc.id)?;
                let sc_dict_expr = convert_evidence_var(context, sc.evidence, Some(sc.constraint), span)?;
                let sc_ty = context.simplify_type(sc.constraint)?;
                let thunk_ty = CoreFnType::Func {
                    args: vec![CoreFnType::Record(Box::new(CoreFnType::Row {
                        fields: Vec::new(),
                        tail: None,
                    }))],
                    ret: Box::new(sc_ty),
                };
                let thunk = Expr::Abs {
                    ann: Ann::with_type(span, Some(thunk_ty.clone())),
                    argument: SmolStr::new("$__unused"),
                    body: Box::new(sc_dict_expr),
                };
                let ps_label = PsString::from_utf8(sc_label.as_str());
                row_fields.push(RowFieldType { label: ps_label.clone(), field_type: thunk_ty });
                fields.push((ps_label, thunk));
            }

            let record_ty = CoreFnType::Record(Box::new(CoreFnType::Row {
                fields: row_fields,
                tail: None,
            }));
            let record_expr = Expr::Literal {
                ann: Ann::with_type(span, Some(record_ty.clone())),
                value: Literal::Object(fields),
            };

            let head_arg_types = extract_instance_head_args(&body_ty)
                .unwrap_or(instance_head_type_args(context, decl.type_id)?);
            let result_adt = CoreFnType::Adt {
                fqn: Qualified::by_module(
                    ModuleName::parse(&class_mod_name),
                    SmolStr::clone(&class_name),
                ),
                args: head_arg_types.clone(),
            };
            let applied_ctor_ty = CoreFnType::Func {
                args: vec![record_ty],
                ret: Box::new(result_adt.clone()),
            };
            let poly_ctor_ty = build_class_dict_ctor_type_for(context, class_file_id, class_type_id)?
                .unwrap_or_else(|| applied_ctor_ty.clone());

            let dict_ctor_name = format_smolstr!("{class_name}$Dict");
            let mut current_ctor_ty = poly_ctor_ty.clone();
            let mut ctor_expr = Expr::Var {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: Some(poly_ctor_ty),
                    meta: Some(Meta::IsNewtype),
                    usage: None,
                },
                value: Qualified::by_module(ModuleName::parse(&class_mod_name), dict_ctor_name),
            };

            let total_args = head_arg_types.len();
            for (idx, arg_ty) in head_arg_types.into_iter().enumerate() {
                let next_ty = if idx + 1 == total_args {
                    applied_ctor_ty.clone()
                } else {
                    instantiate_one_forall(&current_ctor_ty, &arg_ty)
                        .unwrap_or_else(|| applied_ctor_ty.clone())
                };
                ctor_expr = Expr::TypeApp {
                    ann: Ann::with_type(span, Some(next_ty.clone())),
                    expression: Box::new(ctor_expr),
                    type_argument: arg_ty,
                };
                current_ctor_ty = next_ty;
            }

            Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: Some(result_adt),
                    meta: Some(Meta::IsSyntheticApp),
                    usage: None,
                },
                abstraction: Box::new(ctor_expr),
                argument: Box::new(record_expr),
            }
        }
    };

    let mut layer_types = Vec::with_capacity(given_params.len());
    let mut current_ty = Some(body_ty);
    for _ in &given_params {
        layer_types.push(current_ty.clone());
        current_ty =
            current_ty.as_ref().and_then(|ty| TypeSimplifier::<Q>::peel_constraint(ty));
    }

    for (param_ident, layer_ty) in given_params.into_iter().zip(layer_types).rev() {
        body = Expr::Abs {
            ann: Ann::with_type(span, layer_ty),
            argument: param_ident,
            body: Box::new(body),
        };
    }

    Ok(Some(Binding {
        ann: Ann::with_type(span, Some(decl_ty)),
        identifier: ident,
        expression: body,
    }))
}

pub fn collect_exports_and_reexports<Q>(
    context: &mut ConvertContext<'_, Q>,
) -> ConvertResult<(Vec<SmolStr>, BTreeMap<ModuleName, Vec<SmolStr>>)>
where
    Q: checking::ExternalQueries,
{
    let exported = context.queries.exported(context.file_id)?;
    let mut exports = Vec::new();
    let mut seen_exports = BTreeSet::new();

    for &term_id in exported.local.iter() {
        let item = &context.indexed.items[term_id];
        match &item.kind {
            IndexedTermItemKind::Value { .. }
            | IndexedTermItemKind::Foreign { .. }
            | IndexedTermItemKind::Constructor { .. }
            | IndexedTermItemKind::ClassMember { .. } => {
                if let Some(name) = item.name.clone()
                    && seen_exports.insert(SmolStr::clone(&name))
                {
                    exports.push(name);
                }
            }
            IndexedTermItemKind::Operator { .. } => {}
        }
    }

    let instance_items: Vec<InstanceItemId> =
        context.indexed.items.iter_instances().map(|(id, _)| id).collect();
    for instance_id in instance_items {
        let indexed_inst = &context.indexed.items[instance_id];
        let origin = checking::evidence::InstanceCandidateOrigin::Instance(
            context.file_id,
            indexed_inst.id,
        );
        let name = context.instance_name(origin)?;
        if seen_exports.insert(SmolStr::clone(&name)) {
            exports.push(name);
        }
    }

    let derive_items: Vec<DeriveItemId> =
        context.indexed.items.iter_derives().map(|(id, _)| id).collect();
    for derive_id in derive_items {
        let indexed_derive = &context.indexed.items[derive_id];
        let origin = checking::evidence::InstanceCandidateOrigin::Derive(
            context.file_id,
            indexed_derive.id,
        );
        let name = context.instance_name(origin)?;
        if seen_exports.insert(SmolStr::clone(&name)) {
            exports.push(name);
        }
    }

    let mut re_exports: BTreeMap<ModuleName, BTreeSet<SmolStr>> = BTreeMap::new();
    for indirect in exported.indirect.iter() {
        let mod_name = context.module_name_of(indirect.file_id)?;
        let indexed = context.simplifier.indexed_module(indirect.file_id)?;
        let target_mod = ModuleName::parse(&mod_name);
        for &term_id in indirect.terms.iter() {
            let item = &indexed.items[term_id];
            match &item.kind {
                IndexedTermItemKind::Value { .. }
                | IndexedTermItemKind::Foreign { .. }
                | IndexedTermItemKind::Constructor { .. }
                | IndexedTermItemKind::ClassMember { .. } => {
                    if let Some(name) = item.name.clone() {
                        re_exports.entry(target_mod.clone()).or_default().insert(name);
                    }
                }
                IndexedTermItemKind::Operator { .. } => {}
            }
        }
    }

    let re_exports = re_exports
        .into_iter()
        .map(|(module_name, idents)| (module_name, idents.into_iter().collect()))
        .collect();

    Ok((exports, re_exports))
}

pub fn collect_imports<Q>(
    context: &ConvertContext<'_, Q>,
    module_span: SourceSpan,
) -> ConvertResult<Vec<ModuleImport>>
where
    Q: checking::ExternalQueries,
{
    let resolved = context.queries.resolved(context.file_id)?;
    let mut modules: BTreeMap<ModuleName, SourceSpan> = BTreeMap::new();

    for import in resolved.unqualified.values().flatten().chain(resolved.qualified.values().flatten())
    {
        let mod_name = context.module_name_of(import.file)?;
        let span = context.import_span(import.id);
        modules.entry(ModuleName::parse(&mod_name)).or_insert(span);
    }

    for mod_name in &context.referenced_modules {
        modules.entry(ModuleName::parse(mod_name)).or_insert(module_span);
    }

    modules.entry(ModuleName::parse("Prim")).or_insert(module_span);
    modules.entry(ModuleName::parse(&context.module_name)).or_insert(module_span);

    Ok(modules
        .into_iter()
        .map(|(module_name, span)| ModuleImport { ann: Ann::span(span), module_name })
        .collect())
}

pub fn collect_module_comments(source: &str, parsed: &parsing::ParsedModule) -> Vec<Comment> {
    let Some(annotation) = parsed.cst().header().and_then(|header| header.annotation()) else {
        return Vec::new();
    };
    let range = annotation.syntax().text_range();
    let start = usize::from(range.start());
    let end = usize::from(range.end());
    let Some(text) = source.get(start..end) else {
        return Vec::new();
    };
    parse_comments_from_trivia(text)
}

fn parse_comments_from_trivia(text: &str) -> Vec<Comment> {
    let mut comments = Vec::new();
    let bytes = text.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        if bytes[index] == b'-' && index + 1 < bytes.len() && bytes[index + 1] == b'-' {
            let start = index + 2;
            index = start;
            while index < bytes.len() && bytes[index] != b'\n' && bytes[index] != b'\r' {
                index += 1;
            }
            comments.push(Comment::LineComment(SmolStr::new(&text[start..index])));
        } else if bytes[index] == b'{' && index + 1 < bytes.len() && bytes[index + 1] == b'-' {
            let start = index + 2;
            index = start;
            let mut depth = 1usize;
            while index + 1 < bytes.len() && depth > 0 {
                if bytes[index] == b'{' && bytes[index + 1] == b'-' {
                    depth += 1;
                    index += 2;
                } else if bytes[index] == b'-' && bytes[index + 1] == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        comments.push(Comment::BlockComment(SmolStr::new(&text[start..index])));
                        index += 2;
                        break;
                    }
                    index += 2;
                } else {
                    index += 1;
                }
            }
        } else {
            index += 1;
        }
    }
    comments
}

pub fn collect_referenced_modules_from_file(
    _file_id: FileId,
) -> Vec<SmolStr> {
    Vec::new()
}
