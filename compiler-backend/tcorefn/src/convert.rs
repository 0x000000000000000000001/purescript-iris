pub mod binder;
pub mod decls;
pub mod evidence;
pub mod expr;

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;

use building_types::QueryResult;
use checking::evidence::{EvidenceBinderId, InstanceCandidateOrigin, SuperclassId};
use checking::tree as checking_tree;
use files::FileId;
use indexing::{
    DeriveId, ImportId, IndexedModule, IndexedTermItemKind, IndexedTypeItemKind, InstanceId,
    TermItemId, TypeItemId,
};
use line_index::LineIndex;
use rustc_hash::FxHashMap;
use smol_str::{SmolStr, format_smolstr};
use stabilizing::StabilizedModule;
use syntax::SyntaxNode;

use crate::ast::{Module, SourceSpan};
use crate::convert::decls::{
    collect_class_decls, collect_data_decls, collect_decls, collect_exports_and_reexports,
    collect_foreign, collect_imports, collect_module_comments,
};
use crate::convert::expr::mk_field_names;
use crate::error::ConvertError;
use crate::meta::{ConstructorType, Meta};
use crate::simplify_type::TypeSimplifier;
use crate::types::{CoreFnType, ModuleName, SourcePos};

pub type ConvertResult<T> = Result<T, ConvertError>;

pub fn convert_module<Q>(
    queries: &Q,
    file_id: FileId,
    module_path: String,
) -> ConvertResult<Module>
where
    Q: checking::ExternalQueries,
{
    if checking::has_frontend_errors(queries, file_id)? {
        return Err(ConvertError::SourceErrors { file_id });
    }

    let content = queries.content(file_id)?;
    let (parsed, _) = queries.parsed(file_id)?;
    let module_name = parsed
        .module_name(&content)
        .filter(|name| !name.is_empty())
        .ok_or_else(|| ConvertError::Unsupported {
            file_id,
            message: "missing module name".to_owned(),
        })?;
    let root = parsed.syntax_node();
    let line_index = LineIndex::new(&content);
    let comments = collect_module_comments(&content, &parsed);
    let module_span = text_range_to_span(&line_index, root.text_range());

    let stabilized = queries.stabilized(file_id)?;
    let indexed = queries.indexed(file_id)?;
    let lowered = queries.lowered(file_id)?;
    let grouped = queries.grouped(file_id)?;
    let checked_core = queries.checked_core()?;
    let checked = queries.checked(file_id)?;

    let mut context = ConvertContext::new(
        queries,
        file_id,
        SmolStr::clone(&module_name),
        line_index,
        stabilized,
        indexed,
        lowered,
        grouped,
        checked_core,
        checked,
    );

    let data_decls = collect_data_decls(&context)?;
    let class_decls = collect_class_decls(&context)?;
    let foreign = collect_foreign(&context)?;
    let decls = collect_decls(&mut context)?;
    let (exports, re_exports) = collect_exports_and_reexports(&mut context)?;
    let imports = collect_imports(&context, module_span)?;

    Ok(Module {
        source_span: module_span,
        comments,
        module_name: ModuleName::parse(&module_name),
        module_path,
        imports,
        exports,
        re_exports,
        foreign,
        decls,
        data_decls,
        class_decls,
    })
}

pub struct ConvertContext<'q, Q> {
    pub queries: &'q Q,
    pub file_id: FileId,
    pub module_name: SmolStr,
    pub line_index: LineIndex,
    pub stabilized: Arc<StabilizedModule>,
    pub indexed: Arc<IndexedModule>,
    pub lowered: Arc<lowering::LoweredModule>,
    pub grouped: Arc<lowering::GroupedModule>,
    pub checked: Arc<checking::CheckedModule>,
    pub simplifier: TypeSimplifier<'q, Q>,
    pub referenced_modules: BTreeSet<SmolStr>,
    record_pun_names: FxHashMap<lowering::RecordPunId, SmolStr>,
    evidence_names: FxHashMap<EvidenceBinderId, SmolStr>,
    generated_binder_names: FxHashMap<checking_tree::BinderId, SmolStr>,
    instance_names: RefCell<checking_tree::pretty::InstanceNames>,
    next_fresh: u32,
}

impl<'q, Q> ConvertContext<'q, Q>
where
    Q: checking::ExternalQueries,
{
    #[allow(clippy::too_many_arguments)]
    fn new(
        queries: &'q Q,
        file_id: FileId,
        module_name: SmolStr,
        line_index: LineIndex,
        stabilized: Arc<StabilizedModule>,
        indexed: Arc<IndexedModule>,
        lowered: Arc<lowering::LoweredModule>,
        grouped: Arc<lowering::GroupedModule>,
        checked_core: Arc<checking::CheckedCore>,
        checked: Arc<checking::CheckedModule>,
    ) -> ConvertContext<'q, Q> {
        let mut record_pun_names = FxHashMap::default();
        for (_, binder) in lowered.tree.iter_binder() {
            let lowering::BinderKind::Record { record } = binder else { continue };
            for field in record.iter() {
                let lowering::BinderRecordItem::RecordPun { id, name: Some(name) } = field else {
                    continue;
                };
                record_pun_names.insert(*id, SmolStr::clone(name));
            }
        }

        let simplifier = TypeSimplifier::new(
            queries,
            file_id,
            checked_core,
            Arc::clone(&checked),
            Arc::clone(&indexed),
            SmolStr::clone(&module_name),
        );

        ConvertContext {
            queries,
            file_id,
            module_name,
            line_index,
            stabilized,
            indexed,
            lowered,
            grouped,
            checked,
            simplifier,
            referenced_modules: BTreeSet::new(),
            record_pun_names,
            evidence_names: FxHashMap::default(),
            generated_binder_names: FxHashMap::default(),
            instance_names: RefCell::new(checking_tree::pretty::InstanceNames::default()),
            next_fresh: 0,
        }
    }

    pub fn simplify_type(&self, type_id: checking::TypeId) -> QueryResult<CoreFnType> {
        self.simplifier.simplify(type_id)
    }

    pub fn simplify_body_type(
        &self,
        type_id: checking::TypeId,
        skolems: &[(checking::core::ForallBinderId, checking::TypeId)],
    ) -> QueryResult<CoreFnType> {
        self.simplifier.simplify_with_skolems(type_id, skolems)
    }

    pub fn simplify_instance_body_type(
        &self,
        type_id: checking::TypeId,
        rigids: &[checking::TypeId],
    ) -> QueryResult<CoreFnType> {
        self.simplifier.simplify_with_positional_skolems(type_id, rigids)
    }

    pub fn module_name_of(&self, file_id: FileId) -> QueryResult<SmolStr> {
        self.simplifier.module_name(file_id)
    }

    pub fn record_referenced_module(&mut self, file_id: FileId) -> QueryResult<()> {
        let name = self.module_name_of(file_id)?;
        self.referenced_modules.insert(name);
        Ok(())
    }

    pub fn record_referenced_module_name(&mut self, name: SmolStr) {
        self.referenced_modules.insert(name);
    }

    pub fn fresh_local(&mut self, prefix: &str) -> SmolStr {
        let id = self.next_fresh;
        self.next_fresh += 1;
        format_smolstr!("${prefix}{id}")
    }

    pub fn unsupported(&self, message: String) -> ConvertError {
        ConvertError::Unsupported { file_id: self.file_id, message }
    }

    pub fn source_binder_ident(&self, binder_id: lowering::BinderId) -> SmolStr {
        match self.lowered.tree.get_binder_kind(binder_id) {
            Some(lowering::BinderKind::Variable { variable: Some(name) }) => SmolStr::clone(name),
            Some(lowering::BinderKind::Named { named: Some(name), .. }) => SmolStr::clone(name),
            _ => format_smolstr!("$binder{}", binder_id.into_raw().get()),
        }
    }

    pub fn checked_binder_ident(&mut self, binder_id: checking_tree::BinderId) -> SmolStr {
        let binder = &self.checked.tree[binder_id];
        match binder.source {
            checking_tree::BinderSource::Binder(source) => self.source_binder_ident(source),
            checking_tree::BinderSource::Section(source) => {
                format_smolstr!("$section{}", source.into_raw().get())
            }
            checking_tree::BinderSource::Generated { name, .. } => {
                if let Some(existing) = self.generated_binder_names.get(&binder_id) {
                    return SmolStr::clone(existing);
                }
                let base = self.queries.lookup_smol_str(name);
                let ident = format_smolstr!("{base}${}", binder_id.into_raw().into_u32());
                self.generated_binder_names.insert(binder_id, SmolStr::clone(&ident));
                ident
            }
            _ => {
                if let Some(existing) = self.generated_binder_names.get(&binder_id) {
                    return SmolStr::clone(existing);
                }
                let ident = format_smolstr!("$local{}", binder_id.into_raw().into_u32());
                self.generated_binder_names.insert(binder_id, SmolStr::clone(&ident));
                ident
            }
        }
    }

    pub fn named_binder_ident(
        &mut self,
        binder_id: checking_tree::BinderId,
        name: SmolStr,
    ) -> SmolStr {
        match self.checked.tree[binder_id].source {
            checking_tree::BinderSource::Binder(_) => name,
            _ => {
                if let Some(existing) = self.generated_binder_names.get(&binder_id) {
                    return SmolStr::clone(existing);
                }
                let ident = format_smolstr!("{name}${}", binder_id.into_raw().into_u32());
                self.generated_binder_names.insert(binder_id, SmolStr::clone(&ident));
                ident
            }
        }
    }

    pub fn let_binding_ident(&self, source: lowering::LetBindingNameGroupId) -> SmolStr {
        self.lowered
            .tree
            .get_let_binding_group(source)
            .name
            .clone()
            .unwrap_or_else(|| format_smolstr!("$let{}", source.into_raw().into_u32()))
    }

    pub fn record_pun_ident(&self, pun_id: lowering::RecordPunId) -> SmolStr {
        self.record_pun_names
            .get(&pun_id)
            .cloned()
            .unwrap_or_else(|| format_smolstr!("$pun{}", pun_id.into_raw().get()))
    }

    pub fn record_pun_binder_ident(
        &self,
        binder_id: checking_tree::BinderId,
        label: &SmolStr,
    ) -> SmolStr {
        if let checking_tree::BinderSource::Binder(source) = self.checked.tree[binder_id].source
            && let Some(lowering::BinderKind::Record { record }) =
                self.lowered.tree.get_binder_kind(source)
        {
            for field in record.iter() {
                if let lowering::BinderRecordItem::RecordPun { id, name: Some(name) } = field
                    && name == label
                {
                    return self.record_pun_ident(*id);
                }
            }
        }
        SmolStr::clone(label)
    }

    pub fn evidence_binder_ident(
        &mut self,
        binder_id: EvidenceBinderId,
    ) -> QueryResult<SmolStr> {
        if let Some(existing) = self.evidence_names.get(&binder_id) {
            return Ok(SmolStr::clone(existing));
        }
        let constraint = self.checked.evidence[binder_id].constraint;
        let class_name = match self.simplifier.decompose_constraint_head(constraint)? {
            Some((file_id, item_id, _)) => {
                let indexed = self.simplifier.indexed_module(file_id)?;
                indexed.items[item_id]
                    .name
                    .clone()
                    .unwrap_or_else(|| SmolStr::new("Dict"))
            }
            None => SmolStr::new("Dict"),
        };
        let ident = format_smolstr!("dict{class_name}${}", binder_id.0);
        self.evidence_names.insert(binder_id, SmolStr::clone(&ident));
        Ok(ident)
    }

    pub fn constructor_info(
        &self,
        file_id: FileId,
        term_id: TermItemId,
    ) -> ConvertResult<(SmolStr, SmolStr, Meta)> {
        let indexed = self.simplifier.indexed_module(file_id)?;
        let ctor_name = indexed.items[term_id]
            .name
            .clone()
            .unwrap_or_else(|| format_smolstr!("Ctor{}", term_id.into_raw().into_u32()));
        let Some(type_id) = indexed.constructor_type(term_id) else {
            return Err(self.unsupported(format!("constructor {ctor_name} has no parent type")));
        };
        let type_item = &indexed.items[type_id];
        let type_name = type_item
            .name
            .clone()
            .unwrap_or_else(|| format_smolstr!("Type{}", type_id.into_raw().into_u32()));

        let meta = match &type_item.kind {
            IndexedTypeItemKind::Newtype { .. } => Meta::IsNewtype,
            IndexedTypeItemKind::Data { constructors, .. } => {
                let ct = if constructors.len() == 1 {
                    ConstructorType::ProductType
                } else {
                    ConstructorType::SumType
                };
                let checked = self.simplifier.checked_module(file_id)?;
                let arity = checked
                    .tree
                    .lookup_term(term_id)
                    .and_then(|decl_id| match &checked.tree[decl_id].kind {
                        checking_tree::TermDeclarationKind::Constructor(ctor) => {
                            Some(ctor.arguments.len())
                        }
                        _ => None,
                    })
                    .unwrap_or(0);
                Meta::IsConstructor { constructor_type: ct, identifiers: mk_field_names(arity) }
            }
            _ => Meta::IsNewtype,
        };

        Ok((type_name, ctor_name, meta))
    }

    pub fn term_reference_info(
        &self,
        file_id: FileId,
        term_id: TermItemId,
    ) -> ConvertResult<(SmolStr, bool)> {
        let indexed = self.simplifier.indexed_module(file_id)?;
        let item = &indexed.items[term_id];
        let name = item
            .name
            .clone()
            .unwrap_or_else(|| format_smolstr!("term{}", term_id.into_raw().into_u32()));
        let is_foreign = matches!(item.kind, IndexedTermItemKind::Foreign { .. });
        Ok((name, is_foreign))
    }

    pub fn instance_name(&self, origin: InstanceCandidateOrigin) -> QueryResult<SmolStr> {
        let pretty = checking_tree::pretty::Pretty::new(self.queries, &self.checked);
        pretty.render_instance_name_with_cache(
            self.file_id,
            origin,
            &mut self.instance_names.borrow_mut(),
        )
    }

    pub fn instance_reference(
        &self,
        origin: InstanceCandidateOrigin,
    ) -> ConvertResult<(FileId, SmolStr, Option<CoreFnType>)> {
        let ident = self.instance_name(origin)?;
        let (file_id, ty_id) = match origin {
            InstanceCandidateOrigin::Instance(file_id, id) => {
                let checked = self.simplifier.checked_module(file_id)?;
                let ty = checked.lookup_instance(id).map(|inst| inst.signature);
                (file_id, ty)
            }
            InstanceCandidateOrigin::Derive(file_id, id) => {
                let checked = self.simplifier.checked_module(file_id)?;
                let ty = checked.lookup_derived_instance(id).map(|inst| inst.signature);
                (file_id, ty)
            }
        };
        let simplified = ty_id.map(|ty| self.simplify_type(ty)).transpose()?;
        Ok((file_id, ident, simplified))
    }

    pub fn superclass_field_name(&self, superclass: SuperclassId) -> ConvertResult<SmolStr> {
        let checked = self.simplifier.checked_module(superclass.file_id)?;
        let candidate = checked.tree.lookup_type_declaration(superclass.type_id).and_then(
            |decl_id| match &checked.tree[decl_id].declaration {
                checking_tree::TypeDeclarationKind::Class(class_decl) => class_decl
                    .superclasses
                    .iter()
                    .enumerate()
                    .find(|(_, sc)| sc.id == superclass),
                _ => None,
            },
        );
        let (position, base) = match candidate {
            Some((position, sc)) => {
                let name = match self.simplifier.decompose_constraint_head(sc.constraint)? {
                    Some((file_id, item_id, _)) => {
                        let indexed = self.simplifier.indexed_module(file_id)?;
                        indexed.items[item_id]
                            .name
                            .clone()
                            .unwrap_or_else(|| SmolStr::new("Superclass"))
                    }
                    None => SmolStr::new("Superclass"),
                };
                (position, name)
            }
            None => (0, SmolStr::new("Superclass")),
        };
        Ok(format_smolstr!("{base}{position}"))
    }

    pub fn expression_span(&self, expression_id: checking_tree::ExpressionId) -> SourceSpan {
        match self.checked.tree[expression_id].source {
            Some(checking_tree::ExpressionSource::Expression(id)) => self.ast_id_span(id),
            Some(checking_tree::ExpressionSource::DoStatement(id)) => self.ast_id_span(id),
            None => SourceSpan::empty(),
        }
    }

    pub fn binder_span(&self, binder_id: checking_tree::BinderId) -> SourceSpan {
        match self.checked.tree[binder_id].source {
            checking_tree::BinderSource::Binder(id) => self.ast_id_span(id),
            checking_tree::BinderSource::DoStatement(id) => self.ast_id_span(id),
            checking_tree::BinderSource::Operator(id) => self.ast_id_span(id),
            checking_tree::BinderSource::Section(id) => self.ast_id_span(id),
            checking_tree::BinderSource::Generated { .. } => SourceSpan::empty(),
        }
    }

    pub fn term_item_span(&self, term_id: TermItemId) -> SourceSpan {
        match &self.indexed.items[term_id].kind {
            IndexedTermItemKind::Value { equations, signature } => equations
                .first()
                .map(|&id| self.ast_id_span(id))
                .or_else(|| signature.map(|id| self.ast_id_span(id)))
                .unwrap_or_else(SourceSpan::empty),
            IndexedTermItemKind::Foreign { id } => self.ast_id_span(*id),
            IndexedTermItemKind::Constructor { id, .. } => self.ast_id_span(*id),
            IndexedTermItemKind::ClassMember { id, .. } => self.ast_id_span(*id),
            IndexedTermItemKind::Operator { id } => self.ast_id_span(*id),
        }
    }

    pub fn type_item_span(&self, type_id: TypeItemId) -> SourceSpan {
        match &self.indexed.items[type_id].kind {
            IndexedTypeItemKind::Data { equation, signature, .. } => equation
                .map(|id| self.ast_id_span(id))
                .or_else(|| signature.map(|id| self.ast_id_span(id)))
                .unwrap_or_else(SourceSpan::empty),
            IndexedTypeItemKind::Newtype { equation, signature, .. } => equation
                .map(|id| self.ast_id_span(id))
                .or_else(|| signature.map(|id| self.ast_id_span(id)))
                .unwrap_or_else(SourceSpan::empty),
            IndexedTypeItemKind::Class { declaration, signature, .. } => declaration
                .map(|id| self.ast_id_span(id))
                .or_else(|| signature.map(|id| self.ast_id_span(id)))
                .unwrap_or_else(SourceSpan::empty),
            IndexedTypeItemKind::Foreign { id, .. } => self.ast_id_span(*id),
            IndexedTypeItemKind::Synonym { equation, signature } => equation
                .map(|id| self.ast_id_span(id))
                .or_else(|| signature.map(|id| self.ast_id_span(id)))
                .unwrap_or_else(SourceSpan::empty),
            IndexedTypeItemKind::Operator { id } => self.ast_id_span(*id),
        }
    }

    pub fn instance_span(&self, id: InstanceId) -> SourceSpan {
        self.ast_id_span(id)
    }

    pub fn derive_span(&self, id: DeriveId) -> SourceSpan {
        self.ast_id_span(id)
    }

    pub fn import_span(&self, id: ImportId) -> SourceSpan {
        self.ast_id_span(id)
    }

    fn ast_id_span<N: syntax::ast::AstNode>(&self, id: stabilizing::AstId<N>) -> SourceSpan {
        let Some(ptr) = self.stabilized.syntax_ptr(id) else {
            return SourceSpan::empty();
        };
        text_range_to_span(&self.line_index, ptr.text_range())
    }
}

fn text_range_to_span(line_index: &LineIndex, range: syntax::TextRange) -> SourceSpan {
    let start = line_index.line_col(range.start());
    let end = line_index.line_col(range.end());
    SourceSpan::new(
        SourcePos::new(start.line + 1, start.col + 1),
        SourcePos::new(end.line + 1, end.col + 1),
    )
}

#[allow(dead_code)]
fn _unused_syntax(_: &SyntaxNode) {}
