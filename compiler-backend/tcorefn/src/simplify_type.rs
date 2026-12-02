use std::cell::RefCell;
use std::sync::Arc;

use building_types::QueryResult;
use checking::core::{Name, Type, TypeId};
use checking::{CheckedCore, CheckedModule, ExternalQueries};
use files::FileId;
use indexing::{IndexedModule, IndexedTypeItemKind, TypeItemId};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::{SmolStr, format_smolstr};

use crate::ps_string::PsString;
use crate::types::{ConstraintType, CoreFnType, ModuleName, Qualified, RowFieldType};

#[derive(Clone, Default)]
struct TypeEnv {
    bindings: FxHashMap<Name, TypeClosure>,
}

#[derive(Clone)]
struct TypeClosure {
    type_id: TypeId,
    env: Arc<TypeEnv>,
}

#[derive(Clone, PartialEq, Eq)]
struct ExpansionEntry {
    file_id: FileId,
    type_id: TypeItemId,
    arg_size: usize,
}

pub struct TypeSimplifier<'q, Q> {
    queries: &'q Q,
    file_id: FileId,
    checked_core: Arc<CheckedCore>,
    local_checked: Arc<CheckedModule>,
    local_indexed: Arc<IndexedModule>,
    local_module_name: SmolStr,
    checked_cache: RefCell<FxHashMap<FileId, Arc<CheckedModule>>>,
    indexed_cache: RefCell<FxHashMap<FileId, Arc<IndexedModule>>>,
}

impl<'q, Q> TypeSimplifier<'q, Q>
where
    Q: ExternalQueries,
{
    pub fn new(
        queries: &'q Q,
        file_id: FileId,
        checked_core: Arc<CheckedCore>,
        local_checked: Arc<CheckedModule>,
        local_indexed: Arc<IndexedModule>,
        local_module_name: SmolStr,
    ) -> TypeSimplifier<'q, Q> {
        TypeSimplifier {
            queries,
            file_id,
            checked_core,
            local_checked,
            local_indexed,
            local_module_name,
            checked_cache: RefCell::default(),
            indexed_cache: RefCell::default(),
        }
    }

    pub fn checked_module(&self, file_id: FileId) -> QueryResult<Arc<CheckedModule>> {
        if file_id == self.file_id {
            return Ok(Arc::clone(&self.local_checked));
        }
        if let Some(cached) = self.checked_cache.borrow().get(&file_id) {
            return Ok(Arc::clone(cached));
        }
        let checked = self.queries.checked(file_id)?;
        self.checked_cache.borrow_mut().insert(file_id, Arc::clone(&checked));
        Ok(checked)
    }

    pub fn indexed_module(&self, file_id: FileId) -> QueryResult<Arc<IndexedModule>> {
        if file_id == self.file_id {
            return Ok(Arc::clone(&self.local_indexed));
        }
        if let Some(cached) = self.indexed_cache.borrow().get(&file_id) {
            return Ok(Arc::clone(cached));
        }
        let indexed = self.queries.indexed(file_id)?;
        self.indexed_cache.borrow_mut().insert(file_id, Arc::clone(&indexed));
        Ok(indexed)
    }

    pub fn module_name(&self, file_id: FileId) -> QueryResult<SmolStr> {
        if file_id == self.file_id {
            return Ok(SmolStr::clone(&self.local_module_name));
        }
        let indexed = self.indexed_module(file_id)?;
        Ok(indexed.name.clone().unwrap_or_else(|| SmolStr::new("Prim")))
    }

    pub fn render_rigid_name(&self, name: Name) -> QueryResult<SmolStr> {
        let checked = self.checked_module(name.file)?;
        let base = checked
            .lookup_name(name)
            .map(|id| SmolStr::clone(self.queries.lookup_smol_str(id)))
            .unwrap_or_else(|| name.as_text());
        let mod_name = self.module_name(name.file)?;
        let mod_hash = fnv1a_32(mod_name.as_bytes());
        Ok(format_smolstr!("{base}$scope{mod_hash:x}_{}", name.unique))
    }

    pub fn render_unscoped_name(&self, name: Name) -> QueryResult<SmolStr> {
        let checked = self.checked_module(name.file)?;
        let base = checked
            .lookup_name(name)
            .map(|id| SmolStr::clone(self.queries.lookup_smol_str(id)))
            .unwrap_or_else(|| name.as_text());
        Ok(base)
    }

    pub fn simplify(&self, type_id: TypeId) -> QueryResult<CoreFnType> {
        let env = Arc::new(TypeEnv::default());
        let unscoped = FxHashSet::default();
        let mut visited = Vec::new();
        self.simplify_in(type_id, &env, &unscoped, &mut visited)
    }

    pub fn simplify_with_unscoped(
        &self,
        type_id: TypeId,
        unscoped: &FxHashSet<Name>,
    ) -> QueryResult<CoreFnType> {
        let env = Arc::new(TypeEnv::default());
        let mut visited = Vec::new();
        self.simplify_in(type_id, &env, unscoped, &mut visited)
    }

    pub fn simplify_with_skolems(
        &self,
        type_id: TypeId,
        skolems: &[(checking::core::ForallBinderId, TypeId)],
    ) -> QueryResult<CoreFnType> {
        if skolems.is_empty() {
            return self.simplify(type_id);
        }
        let empty = Arc::new(TypeEnv::default());
        let mut bindings = FxHashMap::default();
        for &(binder_id, rigid_id) in skolems {
            let binder = self.queries.lookup_forall_binder(binder_id);
            bindings.insert(
                binder.name,
                TypeClosure { type_id: rigid_id, env: Arc::clone(&empty) },
            );
        }
        let env = Arc::new(TypeEnv { bindings });
        let unscoped = FxHashSet::default();
        let mut visited = Vec::new();
        self.simplify_in(type_id, &env, &unscoped, &mut visited)
    }

    pub fn simplify_with_positional_skolems(
        &self,
        mut type_id: TypeId,
        rigids: &[TypeId],
    ) -> QueryResult<CoreFnType> {
        if rigids.is_empty() {
            return self.simplify(type_id);
        }
        let orig = type_id;
        let mut binders = Vec::new();
        loop {
            match *self.queries.lookup_type(type_id) {
                Type::Forall(binder_id, body) => {
                    binders.push(binder_id);
                    type_id = body;
                }
                Type::Kinded(inner, _) | Type::ConstraintOrigin(inner, _) => {
                    type_id = inner;
                }
                _ => break,
            }
        }
        let skolems: Vec<(checking::core::ForallBinderId, TypeId)> =
            binders.into_iter().zip(rigids.iter().copied()).collect();
        self.simplify_with_skolems(orig, &skolems)
    }

    pub fn simplify_constraint(&self, constraint_id: TypeId) -> QueryResult<Option<ConstraintType>> {
        let env = Arc::new(TypeEnv::default());
        let unscoped = FxHashSet::default();
        let mut visited = Vec::new();
        self.simplify_constraint_in(constraint_id, &env, &unscoped, &mut visited)
    }

    pub fn simplify_constraint_with_unscoped(
        &self,
        constraint_id: TypeId,
        unscoped: &FxHashSet<Name>,
    ) -> QueryResult<Option<ConstraintType>> {
        let env = Arc::new(TypeEnv::default());
        let mut visited = Vec::new();
        self.simplify_constraint_in(constraint_id, &env, unscoped, &mut visited)
    }

    fn render_name(&self, name: Name, unscoped: &FxHashSet<Name>) -> QueryResult<SmolStr> {
        if unscoped.contains(&name) {
            self.render_unscoped_name(name)
        } else {
            self.render_rigid_name(name)
        }
    }

    pub fn unchanged_record_fields(
        &self,
        type_id: TypeId,
        updated: &[PsString],
    ) -> QueryResult<Option<Vec<PsString>>> {
        let simplified = self.simplify(type_id)?;
        match simplified {
            CoreFnType::Record(row) => match *row {
                CoreFnType::Row { fields, tail: None } => {
                    let mut copy = Vec::new();
                    for field in fields {
                        if !updated.contains(&field.label) {
                            copy.push(field.label);
                        }
                    }
                    Ok(Some(copy))
                }
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }

    pub fn record_field_type(
        &self,
        record_type: &CoreFnType,
        label: &PsString,
    ) -> Option<CoreFnType> {
        let CoreFnType::Record(row) = record_type else {
            return None;
        };
        let CoreFnType::Row { fields, .. } = row.as_ref() else {
            return None;
        };
        fields.iter().find(|field| &field.label == label).map(|field| field.field_type.clone())
    }

    pub fn peel_function_arg(func_type: &CoreFnType) -> Option<CoreFnType> {
        match func_type {
            CoreFnType::Func { args, ret } => match args.as_slice() {
                [] => None,
                [_] => Some(ret.as_ref().clone()),
                [_, rest @ ..] => {
                    Some(CoreFnType::Func { args: rest.to_vec(), ret: ret.clone() })
                }
            },
            CoreFnType::ForAll { vars, body } => {
                let inner = TypeSimplifier::<Q>::peel_function_arg(body)?;
                Some(CoreFnType::ForAll { vars: vars.clone(), body: Box::new(inner) })
            }
            CoreFnType::ConstrainedType { constraints, body } => {
                let inner = TypeSimplifier::<Q>::peel_function_arg(body)?;
                Some(CoreFnType::ConstrainedType {
                    constraints: constraints.clone(),
                    body: Box::new(inner),
                })
            }
            _ => None,
        }
    }

    pub fn peel_constraint(ty: &CoreFnType) -> Option<CoreFnType> {
        match ty {
            CoreFnType::ConstrainedType { constraints, body } => match constraints.as_slice() {
                [] => None,
                [_] => Some(body.as_ref().clone()),
                [_, rest @ ..] => Some(CoreFnType::ConstrainedType {
                    constraints: rest.to_vec(),
                    body: body.clone(),
                }),
            },
            CoreFnType::ForAll { vars, body } => {
                let inner = TypeSimplifier::<Q>::peel_constraint(body)?;
                Some(CoreFnType::ForAll { vars: vars.clone(), body: Box::new(inner) })
            }
            _ => None,
        }
    }

    pub fn decompose_constraint_head(
        &self,
        type_id: TypeId,
    ) -> QueryResult<Option<(FileId, TypeItemId, Vec<TypeId>)>> {
        let mut current = type_id;
        let mut args = Vec::new();
        loop {
            match *self.queries.lookup_type(current) {
                Type::Application(func, arg) => {
                    args.push(arg);
                    current = func;
                }
                Type::KindApplication(inner, _)
                | Type::Kinded(inner, _)
                | Type::ConstraintOrigin(inner, _) => {
                    current = inner;
                }
                Type::Constructor(file_id, item_id) | Type::Synonym(file_id, item_id) => {
                    args.reverse();
                    return Ok(Some((file_id, item_id, args)));
                }
                _ => return Ok(None),
            }
        }
    }

    fn simplify_constraint_in(
        &self,
        constraint_id: TypeId,
        env: &Arc<TypeEnv>,
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<Option<ConstraintType>> {
        let (head, args) = self.decompose_spine(constraint_id, env);
        match *self.queries.lookup_type(head.type_id) {
            Type::Constructor(file_id, item_id) | Type::Synonym(file_id, item_id) => {
                let mod_name = self.module_name(file_id)?;
                let indexed = self.indexed_module(file_id)?;
                let class_name = indexed.items[item_id]
                    .name
                    .clone()
                    .unwrap_or_else(|| SmolStr::new("UnknownClass"));
                let fqn = Qualified::by_module(ModuleName::parse(&mod_name), class_name);
                let mut simplified_args = Vec::with_capacity(args.len());
                for arg in &args {
                    simplified_args
                        .push(self.simplify_in(arg.type_id, &arg.env, unscoped, visited)?);
                }
                Ok(Some(ConstraintType { class_name: fqn, args: simplified_args }))
            }
            _ => Ok(None),
        }
    }

    fn decompose_spine(
        &self,
        type_id: TypeId,
        env: &Arc<TypeEnv>,
    ) -> (TypeClosure, Vec<TypeClosure>) {
        let mut current = TypeClosure { type_id, env: Arc::clone(env) };
        let mut args = Vec::new();
        let mut depth = 0usize;
        while depth < 256 {
            depth += 1;
            match *self.queries.lookup_type(current.type_id) {
                Type::Application(func, arg) => {
                    args.push(TypeClosure { type_id: arg, env: Arc::clone(&current.env) });
                    current.type_id = func;
                }
                Type::KindApplication(inner, _)
                | Type::Kinded(inner, _)
                | Type::ConstraintOrigin(inner, _) => {
                    current.type_id = inner;
                }
                Type::Rigid(name, _, _) => {
                    if let Some(replacement) = current.env.bindings.get(&name).cloned() {
                        current = replacement;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        args.reverse();
        (current, args)
    }

    fn type_size(&self, type_id: TypeId, env: &Arc<TypeEnv>, depth: usize) -> usize {
        if depth > 64 {
            return 1;
        }
        match *self.queries.lookup_type(type_id) {
            Type::Application(a, b)
            | Type::KindApplication(a, b)
            | Type::Function(a, b)
            | Type::Constrained(a, b) => {
                1 + self.type_size(a, env, depth + 1) + self.type_size(b, env, depth + 1)
            }
            Type::Forall(_, body) | Type::Kinded(body, _) | Type::ConstraintOrigin(body, _) => {
                1 + self.type_size(body, env, depth + 1)
            }
            Type::Row(row_id) => {
                let row = self.queries.lookup_row_type(row_id);
                let mut total = 1usize;
                for field in row.fields.iter() {
                    total += self.type_size(field.id, env, depth + 1);
                }
                if let Some(tail) = row.tail {
                    total += self.type_size(tail, env, depth + 1);
                }
                total
            }
            Type::Rigid(name, _, _) => {
                if let Some(replacement) = env.bindings.get(&name) {
                    self.type_size(replacement.type_id, &replacement.env, depth + 1)
                } else {
                    1
                }
            }
            _ => 1,
        }
    }

    fn is_recursive_expansion(
        visited: &[ExpansionEntry],
        file_id: FileId,
        type_id: TypeItemId,
        arg_size: usize,
    ) -> bool {
        visited.iter().any(|entry| {
            entry.file_id == file_id && entry.type_id == type_id && arg_size >= entry.arg_size
        })
    }

    fn simplify_in(
        &self,
        type_id: TypeId,
        env: &Arc<TypeEnv>,
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<CoreFnType> {
        let ty = self.queries.lookup_type(type_id).clone();
        match ty {
            Type::KindApplication(inner, _)
            | Type::Kinded(inner, _)
            | Type::ConstraintOrigin(inner, _) => self.simplify_in(inner, env, unscoped, visited),

            Type::Forall(binder_id, body) => {
                let mut vars = Vec::new();
                let mut current_body = body;
                let first_binder = self.queries.lookup_forall_binder(binder_id);
                if !env.bindings.contains_key(&first_binder.name) {
                    vars.push(self.render_name(first_binder.name, unscoped)?);
                }
                loop {
                    match *self.queries.lookup_type(current_body) {
                        Type::Forall(next_binder_id, next_body) => {
                            let next_binder = self.queries.lookup_forall_binder(next_binder_id);
                            if !env.bindings.contains_key(&next_binder.name) {
                                vars.push(self.render_name(next_binder.name, unscoped)?);
                            }
                            current_body = next_body;
                        }
                        Type::Kinded(inner, _) | Type::ConstraintOrigin(inner, _) => {
                            current_body = inner;
                        }
                        _ => break,
                    }
                }
                let simplified_body = self.simplify_in(current_body, env, unscoped, visited)?;
                if vars.is_empty() {
                    Ok(simplified_body)
                } else {
                    Ok(move_quantifiers_to_front(CoreFnType::ForAll {
                        vars,
                        body: Box::new(simplified_body),
                    }))
                }
            }

            Type::Constrained(constraint, body) => {
                let mut constraints = Vec::new();
                if let Some(c) =
                    self.simplify_constraint_in(constraint, env, unscoped, visited)?
                {
                    constraints.push(c);
                }
                let mut current_body = body;
                loop {
                    match *self.queries.lookup_type(current_body) {
                        Type::Constrained(next_c, next_body) => {
                            if let Some(c) =
                                self.simplify_constraint_in(next_c, env, unscoped, visited)?
                            {
                                constraints.push(c);
                            }
                            current_body = next_body;
                        }
                        Type::Kinded(inner, _) | Type::ConstraintOrigin(inner, _) => {
                            current_body = inner;
                        }
                        _ => break,
                    }
                }
                let simplified_body = self.simplify_in(current_body, env, unscoped, visited)?;
                Ok(move_quantifiers_to_front(CoreFnType::ConstrainedType {
                    constraints,
                    body: Box::new(simplified_body),
                }))
            }

            Type::Function(arg, ret) => {
                let arg_t = self.simplify_in(arg, env, unscoped, visited)?;
                let ret_t = self.simplify_in(ret, env, unscoped, visited)?;
                Ok(flatten_func(arg_t, ret_t))
            }

            Type::String(_, literal_id) => {
                let literal = self.queries.lookup_string_literal(literal_id);
                Ok(CoreFnType::TypeLevelString(PsString::from_code_units(
                    literal.as_utf16().to_vec(),
                )))
            }

            Type::Row(row_id) => self.simplify_row(row_id, env, unscoped, visited),

            Type::Rigid(name, _, _) => {
                if let Some(replacement) = env.bindings.get(&name) {
                    self.simplify_in(replacement.type_id, &replacement.env, unscoped, visited)
                } else {
                    Ok(CoreFnType::TypeVar(self.render_name(name, unscoped)?))
                }
            }

            Type::Free(name_id) => {
                Ok(CoreFnType::TypeVar(SmolStr::clone(self.queries.lookup_smol_str(name_id))))
            }

            Type::Unification(_) | Type::Unknown(_) | Type::Integer(_) => Ok(CoreFnType::Any),

            Type::Constructor(..) | Type::Synonym(..) | Type::Application(..) => {
                self.simplify_applied(type_id, env, unscoped, visited)
            }
        }
    }

    fn simplify_row(
        &self,
        row_id: checking::core::RowTypeId,
        env: &Arc<TypeEnv>,
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<CoreFnType> {
        let mut fields = Vec::new();
        let mut seen_rows = FxHashSet::default();
        let tail =
            self.collect_row_fields(row_id, env, unscoped, visited, &mut fields, &mut seen_rows)?;
        Ok(CoreFnType::Row { fields, tail })
    }

    fn collect_row_fields(
        &self,
        row_id: checking::core::RowTypeId,
        env: &Arc<TypeEnv>,
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
        out_fields: &mut Vec<RowFieldType>,
        seen_rows: &mut FxHashSet<checking::core::RowTypeId>,
    ) -> QueryResult<Option<Box<CoreFnType>>> {
        if !seen_rows.insert(row_id) {
            return Ok(Some(Box::new(CoreFnType::Any)));
        }
        let row = self.queries.lookup_row_type(row_id).clone();
        for field in row.fields.iter() {
            let field_type = self.simplify_in(field.id, env, unscoped, visited)?;
            out_fields.push(RowFieldType {
                label: PsString::from_utf8(field.label.as_str()),
                field_type,
            });
        }
        let Some(tail_id) = row.tail else {
            return Ok(None);
        };
        let mut current = TypeClosure { type_id: tail_id, env: Arc::clone(env) };
        loop {
            match *self.queries.lookup_type(current.type_id) {
                Type::Kinded(inner, _)
                | Type::KindApplication(inner, _)
                | Type::ConstraintOrigin(inner, _) => {
                    current.type_id = inner;
                }
                Type::Rigid(name, _, _) => {
                    if let Some(replacement) = current.env.bindings.get(&name).cloned() {
                        current = replacement;
                    } else {
                        return Ok(Some(Box::new(CoreFnType::TypeVar(
                            self.render_name(name, unscoped)?,
                        ))));
                    }
                }
                Type::Row(nested_row_id) => {
                    return self.collect_row_fields(
                        nested_row_id,
                        &current.env,
                        unscoped,
                        visited,
                        out_fields,
                        seen_rows,
                    );
                }
                _ => {
                    let simplified_tail =
                        self.simplify_in(current.type_id, &current.env, unscoped, visited)?;
                    match simplified_tail {
                        CoreFnType::Row { fields: nested_fields, tail: nested_tail } => {
                            out_fields.extend(nested_fields);
                            return Ok(nested_tail);
                        }
                        other => return Ok(Some(Box::new(other))),
                    }
                }
            }
        }
    }

    fn simplify_applied(
        &self,
        type_id: TypeId,
        env: &Arc<TypeEnv>,
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<CoreFnType> {
        let (head, args) = self.decompose_spine(type_id, env);
        let prim = &self.checked_core.prim;

        if args.is_empty() {
            if head.type_id == prim.int {
                return Ok(CoreFnType::Int);
            }
            if head.type_id == prim.number {
                return Ok(CoreFnType::Number);
            }
            if head.type_id == prim.string {
                return Ok(CoreFnType::String);
            }
            if head.type_id == prim.boolean {
                return Ok(CoreFnType::Boolean);
            }
            if head.type_id == prim.char {
                return Ok(CoreFnType::Char);
            }
        } else if args.len() == 1 {
            if head.type_id == prim.array {
                let elem = self.simplify_in(args[0].type_id, &args[0].env, unscoped, visited)?;
                return Ok(CoreFnType::Array(Box::new(elem)));
            }
            if head.type_id == prim.record {
                let row = self.simplify_in(args[0].type_id, &args[0].env, unscoped, visited)?;
                return match row {
                    CoreFnType::Row { .. } => Ok(CoreFnType::Record(Box::new(row))),
                    other => Ok(CoreFnType::Record(Box::new(CoreFnType::Row {
                        fields: Vec::new(),
                        tail: Some(Box::new(other)),
                    }))),
                };
            }
        } else if args.len() == 2 && head.type_id == prim.function {
            let arg_t = self.simplify_in(args[0].type_id, &args[0].env, unscoped, visited)?;
            let ret_t = self.simplify_in(args[1].type_id, &args[1].env, unscoped, visited)?;
            return Ok(flatten_func(arg_t, ret_t));
        }

        match *self.queries.lookup_type(head.type_id) {
            Type::Constructor(file_id, item_id) => {
                let mod_name = self.module_name(file_id)?;
                let indexed = self.indexed_module(file_id)?;
                let item = &indexed.items[item_id];
                let type_name =
                    item.name.clone().unwrap_or_else(|| SmolStr::new("UnknownType"));

                if args.is_empty() && mod_name == "Data.Unit" && type_name == "Unit" {
                    return Ok(CoreFnType::Unit);
                }

                let fqn = Qualified::by_module(ModuleName::parse(&mod_name), type_name.clone());

                if mod_name == "Effect.Aff.Compat" && type_name == "EffectFnAff" {
                    let simplified_args = self.simplify_closures(&args, unscoped, visited)?;
                    return Ok(CoreFnType::Adt { fqn, args: simplified_args });
                }

                match &item.kind {
                    IndexedTypeItemKind::Data { .. }
                    | IndexedTypeItemKind::Foreign { .. }
                    | IndexedTypeItemKind::Class { .. } => {
                        let simplified_args = self.simplify_closures(&args, unscoped, visited)?;
                        Ok(CoreFnType::Adt { fqn, args: simplified_args })
                    }
                    IndexedTypeItemKind::Newtype { .. } => {
                        self.simplify_newtype(file_id, item_id, fqn, &args, unscoped, visited)
                    }
                    IndexedTypeItemKind::Synonym { .. } => {
                        self.simplify_synonym(file_id, item_id, fqn, &args, unscoped, visited)
                    }
                    IndexedTypeItemKind::Operator { .. } => Ok(CoreFnType::Any),
                }
            }
            Type::Synonym(file_id, item_id) => {
                let mod_name = self.module_name(file_id)?;
                let indexed = self.indexed_module(file_id)?;
                let type_name = indexed.items[item_id]
                    .name
                    .clone()
                    .unwrap_or_else(|| SmolStr::new("UnknownSynonym"));
                let fqn = Qualified::by_module(ModuleName::parse(&mod_name), type_name);
                self.simplify_synonym(file_id, item_id, fqn, &args, unscoped, visited)
            }
            _ => {
                let base = self.simplify_in(head.type_id, &head.env, unscoped, visited)?;
                if args.is_empty() {
                    Ok(base)
                } else {
                    let simplified_args = self.simplify_closures(&args, unscoped, visited)?;
                    Ok(CoreFnType::TypeApp { constructor: Box::new(base), args: simplified_args })
                }
            }
        }
    }

    fn simplify_closures(
        &self,
        closures: &[TypeClosure],
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<Vec<CoreFnType>> {
        let mut out = Vec::with_capacity(closures.len());
        for closure in closures {
            out.push(self.simplify_in(closure.type_id, &closure.env, unscoped, visited)?);
        }
        Ok(out)
    }

    fn simplify_newtype(
        &self,
        file_id: FileId,
        item_id: TypeItemId,
        fqn: Qualified,
        args: &[TypeClosure],
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<CoreFnType> {
        let arg_size: usize =
            args.iter().map(|arg| self.type_size(arg.type_id, &arg.env, 0)).sum();
        if TypeSimplifier::<Q>::is_recursive_expansion(visited, file_id, item_id, arg_size) {
            let simplified_args = self.simplify_closures(args, unscoped, visited)?;
            return Ok(CoreFnType::Adt { fqn, args: simplified_args });
        }

        let checked = self.checked_module(file_id)?;
        let underlying = checked.tree.lookup_type_declaration(item_id).and_then(|decl_id| {
            let decl = &checked.tree[decl_id];
            let checking::tree::TypeDeclarationKind::Newtype(data_decl) = &decl.declaration else {
                return None;
            };
            let ctor_id = *data_decl.constructors.first()?;
            let checking::tree::TermDeclarationKind::Constructor(ctor) =
                &checked.tree[ctor_id].kind
            else {
                return None;
            };
            let field_ty = *ctor.arguments.first()?;
            Some((Arc::clone(&data_decl.parameters), field_ty))
        });

        let Some((parameters, field_ty)) = underlying else {
            let simplified_args = self.simplify_closures(args, unscoped, visited)?;
            return Ok(CoreFnType::Adt { fqn, args: simplified_args });
        };

        let mut next_env = TypeEnv::default();
        for (binder_id, arg) in parameters.iter().zip(args.iter()) {
            let binder = self.queries.lookup_forall_binder(*binder_id);
            next_env.bindings.insert(binder.name, arg.clone());
        }
        let next_env = Arc::new(next_env);

        visited.push(ExpansionEntry { file_id, type_id: item_id, arg_size });
        let result = if args.len() <= parameters.len() {
            self.simplify_in(field_ty, &next_env, unscoped, visited)
        } else {
            self.simplify_with_extra_args(
                field_ty,
                &next_env,
                &args[parameters.len()..],
                unscoped,
                visited,
            )
        };
        visited.pop();
        result
    }

    fn simplify_synonym(
        &self,
        file_id: FileId,
        item_id: TypeItemId,
        fqn: Qualified,
        args: &[TypeClosure],
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<CoreFnType> {
        let arg_size: usize =
            args.iter().map(|arg| self.type_size(arg.type_id, &arg.env, 0)).sum();
        if TypeSimplifier::<Q>::is_recursive_expansion(visited, file_id, item_id, arg_size) {
            let simplified_args = self.simplify_closures(args, unscoped, visited)?;
            return Ok(CoreFnType::Adt { fqn, args: simplified_args });
        }

        let checked = self.checked_module(file_id)?;
        let Some(synonym) = checked.lookup_synonym(item_id) else {
            let simplified_args = self.simplify_closures(args, unscoped, visited)?;
            return Ok(CoreFnType::Adt { fqn, args: simplified_args });
        };

        if args.len() < synonym.parameters.len() {
            let simplified_args = self.simplify_closures(args, unscoped, visited)?;
            return Ok(CoreFnType::Adt { fqn, args: simplified_args });
        }

        let mut next_env = TypeEnv::default();
        for (binder, arg) in synonym.parameters.iter().zip(args.iter()) {
            next_env.bindings.insert(binder.name, arg.clone());
        }
        let next_env = Arc::new(next_env);

        visited.push(ExpansionEntry { file_id, type_id: item_id, arg_size });
        let result = if args.len() == synonym.parameters.len() {
            self.simplify_in(synonym.expansion, &next_env, unscoped, visited)
        } else {
            self.simplify_with_extra_args(
                synonym.expansion,
                &next_env,
                &args[synonym.parameters.len()..],
                unscoped,
                visited,
            )
        };
        visited.pop();
        result
    }

    fn simplify_with_extra_args(
        &self,
        body_id: TypeId,
        body_env: &Arc<TypeEnv>,
        extra_args: &[TypeClosure],
        unscoped: &FxHashSet<Name>,
        visited: &mut Vec<ExpansionEntry>,
    ) -> QueryResult<CoreFnType> {
        let (head, mut spine_args) = self.decompose_spine(body_id, body_env);
        spine_args.extend(extra_args.iter().cloned());

        let prim = &self.checked_core.prim;
        if spine_args.len() == 1 && head.type_id == prim.array {
            let elem =
                self.simplify_in(spine_args[0].type_id, &spine_args[0].env, unscoped, visited)?;
            return Ok(CoreFnType::Array(Box::new(elem)));
        }
        if spine_args.len() == 1 && head.type_id == prim.record {
            let row =
                self.simplify_in(spine_args[0].type_id, &spine_args[0].env, unscoped, visited)?;
            return Ok(CoreFnType::Record(Box::new(row)));
        }
        if spine_args.len() == 2 && head.type_id == prim.function {
            let arg_t =
                self.simplify_in(spine_args[0].type_id, &spine_args[0].env, unscoped, visited)?;
            let ret_t =
                self.simplify_in(spine_args[1].type_id, &spine_args[1].env, unscoped, visited)?;
            return Ok(flatten_func(arg_t, ret_t));
        }

        match *self.queries.lookup_type(head.type_id) {
            Type::Constructor(file_id, item_id) => {
                let mod_name = self.module_name(file_id)?;
                let indexed = self.indexed_module(file_id)?;
                let item = &indexed.items[item_id];
                let type_name =
                    item.name.clone().unwrap_or_else(|| SmolStr::new("UnknownType"));
                let fqn = Qualified::by_module(ModuleName::parse(&mod_name), type_name.clone());
                if mod_name == "Effect.Aff.Compat" && type_name == "EffectFnAff" {
                    let simplified_args = self.simplify_closures(&spine_args, unscoped, visited)?;
                    return Ok(CoreFnType::Adt { fqn, args: simplified_args });
                }
                match &item.kind {
                    IndexedTypeItemKind::Data { .. }
                    | IndexedTypeItemKind::Foreign { .. }
                    | IndexedTypeItemKind::Class { .. } => {
                        let simplified_args =
                            self.simplify_closures(&spine_args, unscoped, visited)?;
                        Ok(CoreFnType::Adt { fqn, args: simplified_args })
                    }
                    IndexedTypeItemKind::Newtype { .. } => {
                        self.simplify_newtype(file_id, item_id, fqn, &spine_args, unscoped, visited)
                    }
                    IndexedTypeItemKind::Synonym { .. } => {
                        self.simplify_synonym(file_id, item_id, fqn, &spine_args, unscoped, visited)
                    }
                    IndexedTypeItemKind::Operator { .. } => Ok(CoreFnType::Any),
                }
            }
            Type::Synonym(file_id, item_id) => {
                let mod_name = self.module_name(file_id)?;
                let indexed = self.indexed_module(file_id)?;
                let type_name = indexed.items[item_id]
                    .name
                    .clone()
                    .unwrap_or_else(|| SmolStr::new("UnknownSynonym"));
                let fqn = Qualified::by_module(ModuleName::parse(&mod_name), type_name);
                self.simplify_synonym(file_id, item_id, fqn, &spine_args, unscoped, visited)
            }
            _ => {
                let base = self.simplify_in(head.type_id, &head.env, unscoped, visited)?;
                let simplified_args = self.simplify_closures(&spine_args, unscoped, visited)?;
                Ok(CoreFnType::TypeApp { constructor: Box::new(base), args: simplified_args })
            }
        }
    }
}

fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut hash = 0x811c9dc5u32;
    for &byte in bytes {
        hash ^= u32::from(byte);
        hash = hash.wrapping_mul(0x01000193);
    }
    hash
}

fn flatten_func(arg: CoreFnType, ret: CoreFnType) -> CoreFnType {
    match ret {
        CoreFnType::Func { mut args, ret } => {
            args.insert(0, arg);
            CoreFnType::Func { args, ret }
        }
        other => CoreFnType::Func { args: vec![arg], ret: Box::new(other) },
    }
}

pub fn move_quantifiers_to_front(ty: CoreFnType) -> CoreFnType {
    let mut vars: Vec<SmolStr> = Vec::new();
    let mut constraints: Vec<ConstraintType> = Vec::new();
    let mut current = ty;
    loop {
        match current {
            CoreFnType::ForAll { vars: next_vars, body } => {
                let mut body = *body;
                for v in next_vars {
                    let mut c_free = FxHashSet::default();
                    for c in &constraints {
                        for arg in &c.args {
                            collect_all_type_vars(arg, &mut c_free);
                        }
                    }
                    if c_free.contains(&v) || vars.contains(&v) {
                        let mut used = c_free;
                        used.extend(vars.iter().cloned());
                        collect_all_type_vars(&body, &mut used);
                        let fresh = gen_pure_name(&v, &used);
                        replace_type_var(&mut body, &v, &fresh);
                        vars.push(fresh);
                    } else {
                        vars.push(v);
                    }
                }
                current = body;
            }
            CoreFnType::ConstrainedType { constraints: next_constraints, body } => {
                constraints.extend(next_constraints);
                current = *body;
            }
            other => {
                current = other;
                break;
            }
        }
    }
    let with_constraints = if constraints.is_empty() {
        current
    } else {
        CoreFnType::ConstrainedType { constraints, body: Box::new(current) }
    };
    if vars.is_empty() {
        with_constraints
    } else {
        CoreFnType::ForAll { vars, body: Box::new(with_constraints) }
    }
}

fn collect_all_type_vars(ty: &CoreFnType, out: &mut FxHashSet<SmolStr>) {
    match ty {
        CoreFnType::TypeVar(name) => {
            out.insert(SmolStr::clone(name));
        }
        CoreFnType::Array(elem) | CoreFnType::Record(elem) => collect_all_type_vars(elem, out),
        CoreFnType::Func { args, ret } => {
            for arg in args {
                collect_all_type_vars(arg, out);
            }
            collect_all_type_vars(ret, out);
        }
        CoreFnType::Adt { args, .. } => {
            for arg in args {
                collect_all_type_vars(arg, out);
            }
        }
        CoreFnType::Row { fields, tail } => {
            for field in fields {
                collect_all_type_vars(&field.field_type, out);
            }
            if let Some(tail) = tail {
                collect_all_type_vars(tail, out);
            }
        }
        CoreFnType::TypeApp { constructor, args } => {
            collect_all_type_vars(constructor, out);
            for arg in args {
                collect_all_type_vars(arg, out);
            }
        }
        CoreFnType::ForAll { vars, body } => {
            for v in vars {
                out.insert(SmolStr::clone(v));
            }
            collect_all_type_vars(body, out);
        }
        CoreFnType::ConstrainedType { constraints, body } => {
            for c in constraints {
                for arg in &c.args {
                    collect_all_type_vars(arg, out);
                }
            }
            collect_all_type_vars(body, out);
        }
        CoreFnType::Int
        | CoreFnType::Number
        | CoreFnType::String
        | CoreFnType::Boolean
        | CoreFnType::Char
        | CoreFnType::Unit
        | CoreFnType::Any
        | CoreFnType::TypeLevelString(_) => {}
    }
}

fn gen_pure_name(base: &SmolStr, used: &FxHashSet<SmolStr>) -> SmolStr {
    let mut index = 1usize;
    loop {
        let candidate = format_smolstr!("{base}{index}");
        if !used.contains(&candidate) {
            return candidate;
        }
        index += 1;
    }
}

fn replace_type_var(ty: &mut CoreFnType, from: &SmolStr, to: &SmolStr) {
    match ty {
        CoreFnType::TypeVar(name) => {
            if name == from {
                *name = SmolStr::clone(to);
            }
        }
        CoreFnType::Array(elem) | CoreFnType::Record(elem) => replace_type_var(elem, from, to),
        CoreFnType::Func { args, ret } => {
            for arg in args {
                replace_type_var(arg, from, to);
            }
            replace_type_var(ret, from, to);
        }
        CoreFnType::Adt { args, .. } => {
            for arg in args {
                replace_type_var(arg, from, to);
            }
        }
        CoreFnType::Row { fields, tail } => {
            for field in fields {
                replace_type_var(&mut field.field_type, from, to);
            }
            if let Some(tail) = tail {
                replace_type_var(tail, from, to);
            }
        }
        CoreFnType::TypeApp { constructor, args } => {
            replace_type_var(constructor, from, to);
            for arg in args {
                replace_type_var(arg, from, to);
            }
        }
        CoreFnType::ForAll { vars, body } => {
            if !vars.contains(from) {
                replace_type_var(body, from, to);
            }
        }
        CoreFnType::ConstrainedType { constraints, body } => {
            for c in constraints {
                for arg in &mut c.args {
                    replace_type_var(arg, from, to);
                }
            }
            replace_type_var(body, from, to);
        }
        CoreFnType::Int
        | CoreFnType::Number
        | CoreFnType::String
        | CoreFnType::Boolean
        | CoreFnType::Char
        | CoreFnType::Unit
        | CoreFnType::Any
        | CoreFnType::TypeLevelString(_) => {}
    }
}
