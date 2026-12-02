use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::{SmolStr, format_smolstr};

use crate::ast::{Bind, Binder, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal, Module};
use crate::passes::cse::{cse_sentinel_hint, is_cse_sentinel};
use crate::types::QualifiedBy;

#[derive(Clone)]
struct RenameState {
    bound_names: FxHashMap<SmolStr, SmolStr>,
    used_names: FxHashSet<SmolStr>,
}

impl RenameState {
    fn new(initial: impl IntoIterator<Item = SmolStr>) -> RenameState {
        let mut bound_names = FxHashMap::default();
        let mut used_names = FxHashSet::default();
        for ident in initial {
            bound_names.insert(SmolStr::clone(&ident), SmolStr::clone(&ident));
            used_names.insert(ident);
        }
        RenameState { bound_names, used_names }
    }

    fn update_scope(&mut self, ident: &SmolStr) -> SmolStr {
        if ident == "$__unused" {
            return SmolStr::clone(ident);
        }
        let base_name = if let Some(hint) = cse_sentinel_hint(ident.as_str()) {
            if hint.is_empty() {
                SmolStr::new("v")
            } else {
                SmolStr::new(hint)
            }
        } else {
            SmolStr::clone(ident)
        };
        let renamed = if self.used_names.contains(&base_name) {
            let mut idx = 1u32;
            loop {
                let candidate = format_smolstr!("{base_name}{idx}");
                if !self.used_names.contains(&candidate) {
                    break candidate;
                }
                idx += 1;
            }
        } else {
            base_name
        };
        self.bound_names.insert(SmolStr::clone(ident), SmolStr::clone(&renamed));
        self.used_names.insert(SmolStr::clone(&renamed));
        renamed
    }

    fn lookup_ident(&self, ident: &SmolStr) -> SmolStr {
        if ident == "$__unused" {
            return SmolStr::clone(ident);
        }
        self.bound_names
            .get(ident)
            .cloned()
            .unwrap_or_else(|| SmolStr::clone(ident))
    }
}

pub fn rename_in_module(mut module: Module) -> Module {
    let mut state = RenameState::new(
        module.foreign.iter().map(|f| SmolStr::clone(&f.identifier)),
    );
    rename_in_decls(&mut state, &mut module.decls);
    for export in &mut module.exports {
        *export = state.lookup_ident(export);
    }
    module
}

fn is_plain_ident(ident: &str) -> bool {
    !is_cse_sentinel(ident)
}

fn rename_in_decls(state: &mut RenameState, decls: &mut [Bind]) {
    for bind in decls.iter_mut() {
        rename_decl_names(state, false, bind);
    }
    for bind in decls.iter_mut() {
        rename_decl_names(state, true, bind);
    }
    for bind in decls.iter_mut() {
        rename_decl_values(state, bind);
    }
}

fn rename_decl_names(state: &mut RenameState, is_second_pass: bool, bind: &mut Bind) {
    match bind {
        Bind::NonRec(binding) => {
            if is_second_pass != is_plain_ident(binding.identifier.as_str()) {
                binding.identifier = state.update_scope(&binding.identifier);
            }
        }
        Bind::Rec(bindings) => {
            for binding in bindings {
                if is_second_pass != is_plain_ident(binding.identifier.as_str()) {
                    binding.identifier = state.update_scope(&binding.identifier);
                }
            }
        }
    }
}

fn rename_decl_values(state: &mut RenameState, bind: &mut Bind) {
    match bind {
        Bind::NonRec(binding) => rename_in_expr(state, &mut binding.expression),
        Bind::Rec(bindings) => {
            for binding in bindings {
                rename_in_expr(state, &mut binding.expression);
            }
        }
    }
}

fn rename_in_expr(state: &mut RenameState, expr: &mut Expr) {
    match expr {
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => {
                for item in items {
                    rename_in_expr(state, item);
                }
            }
            Literal::Object(fields) => {
                for (_, val) in fields {
                    rename_in_expr(state, val);
                }
            }
            Literal::Int(_)
            | Literal::Number(_)
            | Literal::String(_)
            | Literal::Char(_)
            | Literal::Boolean(_) => {}
        },
        Expr::Constructor { .. } => {}
        Expr::Accessor { expression, .. } | Expr::TypeApp { expression, .. } => {
            rename_in_expr(state, expression);
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            rename_in_expr(state, expression);
            for (_, val) in updates {
                rename_in_expr(state, val);
            }
        }
        Expr::Abs { argument, body, .. } => {
            let mut scoped = state.clone();
            *argument = scoped.update_scope(argument);
            rename_in_expr(&mut scoped, body);
        }
        Expr::App { abstraction, argument, .. } => {
            rename_in_expr(state, abstraction);
            rename_in_expr(state, argument);
        }
        Expr::Var { value, .. } => {
            let is_local = matches!(value.qualifier, QualifiedBy::SourcePos(_));
            if is_local || !is_plain_ident(value.identifier.as_str()) {
                value.identifier = state.lookup_ident(&value.identifier);
            }
        }
        Expr::Case { expressions, alternatives, .. } => {
            let mut scoped = state.clone();
            for e in expressions {
                rename_in_expr(&mut scoped, e);
            }
            for alt in alternatives {
                rename_in_case_alternative(&mut scoped, alt);
            }
        }
        Expr::Let { binds, expression, .. } => {
            let mut scoped = state.clone();
            rename_in_decls(&mut scoped, binds);
            rename_in_expr(&mut scoped, expression);
        }
    }
}

fn rename_in_case_alternative(state: &mut RenameState, alt: &mut CaseAlternative) {
    let mut scoped = state.clone();
    for binder in &mut alt.binders {
        rename_in_binder(&mut scoped, binder);
    }
    match &mut alt.result {
        CaseResult::Unguarded(e) => rename_in_expr(&mut scoped, e),
        CaseResult::Guarded(guards) => {
            for GuardedExpr { guard, expression } in guards {
                rename_in_expr(&mut scoped, guard);
                rename_in_expr(&mut scoped, expression);
            }
        }
    }
}

fn rename_in_binder(state: &mut RenameState, binder: &mut Binder) {
    match binder {
        Binder::NullBinder { .. } => {}
        Binder::VarBinder { identifier, .. } => {
            *identifier = state.update_scope(identifier);
        }
        Binder::NamedBinder { identifier, binder: inner, .. } => {
            *identifier = state.update_scope(identifier);
            rename_in_binder(state, inner);
        }
        Binder::ConstructorBinder { binders, .. } => {
            for b in binders {
                rename_in_binder(state, b);
            }
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => {
                for b in items {
                    rename_in_binder(state, b);
                }
            }
            Literal::Object(fields) => {
                for (_, b) in fields {
                    rename_in_binder(state, b);
                }
            }
            Literal::Int(_)
            | Literal::Number(_)
            | Literal::String(_)
            | Literal::Char(_)
            | Literal::Boolean(_) => {}
        },
    }
}
