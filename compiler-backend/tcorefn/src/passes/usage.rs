use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use smol_str::SmolStr;

use crate::ast::{
    Ann, Bind, Binder, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal, Module,
};
use crate::types::QualifiedBy;
use crate::usage::{BindingId, BindingUsage, LastLocalUse, UsageInfo, VariableUse};

type Scope = BTreeMap<SmolStr, BindingId>;
type Uses = BTreeMap<BindingId, (Option<BigInt>, bool)>;
type Live = BTreeSet<BindingId>;

pub fn annotate_usage(mut module: Module) -> Module {
    for bind in &mut module.decls {
        clear_bind_usage(bind);
    }

    let mut next_id = 0u32;
    for bind in &mut module.decls {
        number_top_bind(bind, &mut next_id);
    }

    for bind in &mut module.decls {
        count_top_bind(bind);
    }

    let mut blocked = BTreeSet::new();
    for bind in &module.decls {
        collect_blocked_in_bind(bind, &mut blocked);
    }

    for bind in &mut module.decls {
        last_top_bind(&blocked, bind);
    }

    module
}

fn clear_bind_usage(bind: &mut Bind) {
    match bind {
        Bind::NonRec(binding) => {
            binding.ann.usage = None;
            clear_expr_usage(&mut binding.expression);
        }
        Bind::Rec(bindings) => {
            for binding in bindings {
                binding.ann.usage = None;
                clear_expr_usage(&mut binding.expression);
            }
        }
    }
}

fn clear_expr_usage(expr: &mut Expr) {
    expr.annotation_mut().usage = None;
    match expr {
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => {
                for item in items {
                    clear_expr_usage(item);
                }
            }
            Literal::Object(fields) => {
                for (_, item) in fields {
                    clear_expr_usage(item);
                }
            }
            Literal::Int(_)
            | Literal::Number(_)
            | Literal::String(_)
            | Literal::Char(_)
            | Literal::Boolean(_) => {}
        },
        Expr::Constructor { .. } | Expr::Var { .. } => {}
        Expr::Accessor { expression, .. } | Expr::TypeApp { expression, .. } => {
            clear_expr_usage(expression);
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            clear_expr_usage(expression);
            for (_, val) in updates {
                clear_expr_usage(val);
            }
        }
        Expr::Abs { body, .. } => clear_expr_usage(body),
        Expr::App { abstraction, argument, .. } => {
            clear_expr_usage(abstraction);
            clear_expr_usage(argument);
        }
        Expr::Case { expressions, alternatives, .. } => {
            for e in expressions {
                clear_expr_usage(e);
            }
            for alt in alternatives {
                for binder in &mut alt.binders {
                    clear_binder_usage(binder);
                }
                match &mut alt.result {
                    CaseResult::Unguarded(e) => clear_expr_usage(e),
                    CaseResult::Guarded(guards) => {
                        for g in guards {
                            clear_expr_usage(&mut g.guard);
                            clear_expr_usage(&mut g.expression);
                        }
                    }
                }
            }
        }
        Expr::Let { binds, expression, .. } => {
            for bind in binds {
                clear_bind_usage(bind);
            }
            clear_expr_usage(expression);
        }
    }
}

fn clear_binder_usage(binder: &mut Binder) {
    binder.annotation_mut().usage = None;
    match binder {
        Binder::NullBinder { .. } | Binder::VarBinder { .. } => {}
        Binder::NamedBinder { binder: inner, .. } => clear_binder_usage(inner),
        Binder::ConstructorBinder { binders, .. } => {
            for b in binders {
                clear_binder_usage(b);
            }
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => {
                for b in items {
                    clear_binder_usage(b);
                }
            }
            Literal::Object(fields) => {
                for (_, b) in fields {
                    clear_binder_usage(b);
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

fn binding_id(ann: &Ann) -> Option<BindingId> {
    ann.usage.as_ref().and_then(|u| u.binding_usage.as_ref()).map(|b| b.binding_id)
}

fn occurrence_id(ann: &Ann) -> Option<BindingId> {
    ann.usage.as_ref().and_then(|u| u.variable_use).map(|v| v.binding_id)
}

fn fresh_binding(ann: &mut Ann, next_id: &mut u32) -> BindingId {
    let id = BindingId(*next_id);
    *next_id += 1;
    let info = ann.usage.get_or_insert_with(UsageInfo::default);
    info.binding_usage = Some(BindingUsage {
        binding_id: id,
        max_uses: None,
        has_escaping_use_context: None,
    });
    id
}

fn number_top_bind(bind: &mut Bind, next_id: &mut u32) {
    let empty = Scope::new();
    match bind {
        Bind::NonRec(binding) => number_expr(&empty, &mut binding.expression, next_id),
        Bind::Rec(bindings) => {
            for binding in bindings {
                number_expr(&empty, &mut binding.expression, next_id);
            }
        }
    }
}

fn number_expr(scope: &Scope, expr: &mut Expr, next_id: &mut u32) {
    match expr {
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => {
                for item in items {
                    number_expr(scope, item, next_id);
                }
            }
            Literal::Object(fields) => {
                for (_, item) in fields {
                    number_expr(scope, item, next_id);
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
            number_expr(scope, expression, next_id);
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            number_expr(scope, expression, next_id);
            for (_, val) in updates {
                number_expr(scope, val, next_id);
            }
        }
        Expr::Abs { ann, argument, body } => {
            let id = fresh_binding(ann, next_id);
            let mut body_scope = scope.clone();
            body_scope.insert(SmolStr::clone(argument), id);
            number_expr(&body_scope, body, next_id);
        }
        Expr::App { abstraction, argument, .. } => {
            number_expr(scope, abstraction, next_id);
            number_expr(scope, argument, next_id);
        }
        Expr::Var { ann, value } => match &value.qualifier {
            QualifiedBy::ModuleName(_) => {}
            QualifiedBy::SourcePos(_) => {
                if let Some(&key) = scope.get(&value.identifier) {
                    let info = ann.usage.get_or_insert_with(UsageInfo::default);
                    info.variable_use = Some(VariableUse {
                        binding_id: key,
                        last_local_use: LastLocalUse::UnknownLastLocalUse,
                    });
                }
            }
        },
        Expr::Case { expressions, alternatives, .. } => {
            for e in expressions {
                number_expr(scope, e, next_id);
            }
            for alt in alternatives {
                number_alt(scope, alt, next_id);
            }
        }
        Expr::Let { binds, expression, .. } => {
            let mut cur_scope = scope.clone();
            number_binds(&mut cur_scope, binds, next_id);
            number_expr(&cur_scope, expression, next_id);
        }
    }
}

fn number_binds(scope: &mut Scope, binds: &mut [Bind], next_id: &mut u32) {
    for bind in binds {
        match bind {
            Bind::NonRec(binding) => {
                number_expr(scope, &mut binding.expression, next_id);
                let id = fresh_binding(&mut binding.ann, next_id);
                scope.insert(SmolStr::clone(&binding.identifier), id);
            }
            Bind::Rec(bindings) => {
                for binding in bindings.iter_mut() {
                    let id = fresh_binding(&mut binding.ann, next_id);
                    scope.insert(SmolStr::clone(&binding.identifier), id);
                }
                for binding in bindings.iter_mut() {
                    number_expr(scope, &mut binding.expression, next_id);
                }
            }
        }
    }
}

fn number_alt(scope: &Scope, alt: &mut CaseAlternative, next_id: &mut u32) {
    let mut alt_scope = scope.clone();
    number_binders(&mut alt_scope, &mut alt.binders, next_id);
    match &mut alt.result {
        CaseResult::Unguarded(e) => number_expr(&alt_scope, e, next_id),
        CaseResult::Guarded(guards) => {
            for GuardedExpr { guard, expression } in guards {
                number_expr(&alt_scope, guard, next_id);
                number_expr(&alt_scope, expression, next_id);
            }
        }
    }
}

fn number_binders(scope: &mut Scope, binders: &mut [Binder], next_id: &mut u32) {
    for binder in binders {
        number_binder(scope, binder, next_id);
    }
}

fn number_binder(scope: &mut Scope, binder: &mut Binder, next_id: &mut u32) {
    match binder {
        Binder::VarBinder { ann, identifier } => {
            let id = fresh_binding(ann, next_id);
            scope.insert(SmolStr::clone(identifier), id);
        }
        Binder::NamedBinder { ann, identifier, binder: inner } => {
            let id = fresh_binding(ann, next_id);
            scope.insert(SmolStr::clone(identifier), id);
            number_binder(scope, inner, next_id);
        }
        Binder::ConstructorBinder { binders, .. } => {
            number_binders(scope, binders, next_id);
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => number_binders(scope, items, next_id),
            Literal::Object(fields) => {
                for (_, inner) in fields {
                    number_binder(scope, inner, next_id);
                }
            }
            Literal::Int(_)
            | Literal::Number(_)
            | Literal::String(_)
            | Literal::Char(_)
            | Literal::Boolean(_) => {}
        },
        Binder::NullBinder { .. } => {}
    }
}

fn merge_uses<F>(mut a: Uses, b: Uses, combine: F) -> Uses
where
    F: Fn(BigInt, BigInt) -> BigInt,
{
    for (key, (cb, eb)) in b {
        match a.remove(&key) {
            Some((ca, ea)) => {
                let merged_count = match (ca, cb) {
                    (Some(x), Some(y)) => Some(combine(x, y)),
                    _ => None,
                };
                a.insert(key, (merged_count, ea || eb));
            }
            None => {
                a.insert(key, (cb, eb));
            }
        }
    }
    a
}

fn add_uses(a: Uses, b: Uses) -> Uses {
    merge_uses(a, b, |x, y| x + y)
}

fn max_uses(a: Uses, b: Uses) -> Uses {
    merge_uses(a, b, |x, y| if x >= y { x } else { y })
}

fn set_bound(uses: &Uses, ann: &mut Ann) {
    if let Some(usage) = ann.usage.as_mut()
        && let Some(binding) = usage.binding_usage.as_mut()
    {
        let (count, escaping) = match uses.get(&binding.binding_id) {
            Some((c, e)) => (c.clone(), *e),
            None => (Some(BigInt::from(0u32)), false),
        };
        binding.max_uses = count;
        binding.has_escaping_use_context = Some(escaping);
    }
}

fn count_top_bind(bind: &mut Bind) {
    match bind {
        Bind::NonRec(binding) => {
            let _ = count_expr(true, &mut binding.expression);
        }
        Bind::Rec(bindings) => {
            for binding in bindings {
                let _ = count_expr(true, &mut binding.expression);
            }
        }
    }
}

fn count_expr(escaping: bool, expr: &mut Expr) -> Uses {
    match expr {
        Expr::Literal { value, .. } => {
            let mut acc = Uses::new();
            match value {
                Literal::Array(items) => {
                    for item in items {
                        let more = count_expr(escaping, item);
                        acc = add_uses(acc, more);
                    }
                }
                Literal::Object(fields) => {
                    for (_, item) in fields {
                        let more = count_expr(escaping, item);
                        acc = add_uses(acc, more);
                    }
                }
                Literal::Int(_)
                | Literal::Number(_)
                | Literal::String(_)
                | Literal::Char(_)
                | Literal::Boolean(_) => {}
            }
            acc
        }
        Expr::Constructor { .. } => Uses::new(),
        Expr::Accessor { expression, .. } | Expr::TypeApp { expression, .. } => {
            count_expr(escaping, expression)
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            let mut acc = count_expr(escaping, expression);
            for (_, val) in updates {
                let more = count_expr(escaping, val);
                acc = add_uses(acc, more);
            }
            acc
        }
        Expr::Abs { ann, body, .. } => {
            let mut body_uses = count_expr(true, body);
            set_bound(&body_uses, ann);
            if let Some(key) = binding_id(ann) {
                body_uses.remove(&key);
            }
            let mut captured = Uses::new();
            for (key, (_, body_escaping)) in body_uses {
                captured.insert(key, (None, escaping || body_escaping));
            }
            captured
        }
        Expr::App { abstraction, argument, .. } => {
            let fu = count_expr(true, abstraction);
            let xu = count_expr(true, argument);
            add_uses(fu, xu)
        }
        Expr::Var { ann, .. } => {
            let mut uses = Uses::new();
            if let Some(key) = occurrence_id(ann) {
                uses.insert(key, (Some(BigInt::from(1u32)), escaping));
            }
            uses
        }
        Expr::Case { expressions, alternatives, .. } => {
            let mut scrutinee_uses = Uses::new();
            for scrut in expressions {
                let more = count_expr(false, scrut);
                scrutinee_uses = add_uses(scrutinee_uses, more);
            }
            let has_guards = alternatives
                .iter()
                .any(|alt| matches!(alt.result, CaseResult::Guarded(_)));
            let mut alt_uses = Uses::new();
            for alt in alternatives {
                let more = count_alt(escaping, alt);
                alt_uses = if has_guards {
                    add_uses(alt_uses, more)
                } else {
                    max_uses(alt_uses, more)
                };
            }
            add_uses(scrutinee_uses, alt_uses)
        }
        Expr::Let { binds, expression, .. } => {
            let body_uses = count_expr(escaping, expression);
            count_binds(binds, body_uses)
        }
    }
}

fn count_binds(binds: &mut [Bind], mut next_uses: Uses) -> Uses {
    for bind in binds.iter_mut().rev() {
        next_uses = count_bind(bind, next_uses);
    }
    next_uses
}

fn count_bind(bind: &mut Bind, mut next_uses: Uses) -> Uses {
    match bind {
        Bind::NonRec(binding) => {
            let key = binding_id(&binding.ann);
            let escaping = match key {
                Some(k) => next_uses.get(&k).map(|(_, e)| *e).unwrap_or(false),
                None => true,
            };
            let expr_uses = count_expr(escaping, &mut binding.expression);
            set_bound(&next_uses, &mut binding.ann);
            if let Some(k) = key {
                next_uses.remove(&k);
            }
            add_uses(expr_uses, next_uses)
        }
        Bind::Rec(bindings) => {
            let mut rec_uses = Uses::new();
            for binding in bindings.iter_mut() {
                let u = count_expr(true, &mut binding.expression);
                rec_uses = add_uses(rec_uses, u);
            }
            let mut repeated = Uses::new();
            for (k, (_, esc)) in rec_uses {
                repeated.insert(k, (None, esc));
            }
            let mut total = add_uses(next_uses, repeated);
            let mut keys = Vec::new();
            for binding in bindings.iter_mut() {
                set_bound(&total, &mut binding.ann);
                if let Some(k) = binding_id(&binding.ann) {
                    keys.push(k);
                }
            }
            for k in keys {
                total.remove(&k);
            }
            total
        }
    }
}

fn count_alt(escaping: bool, alt: &mut CaseAlternative) -> Uses {
    let mut uses = match &mut alt.result {
        CaseResult::Unguarded(e) => count_expr(escaping, e),
        CaseResult::Guarded(guards) => {
            let mut acc = Uses::new();
            for GuardedExpr { guard, expression } in guards {
                let gu = count_expr(false, guard);
                let eu = count_expr(escaping, expression);
                acc = add_uses(acc, add_uses(gu, eu));
            }
            acc
        }
    };
    let mut ids = Vec::new();
    for binder in &mut alt.binders {
        set_bound_in_binder(&uses, binder, &mut ids);
    }
    for id in ids {
        uses.remove(&id);
    }
    uses
}

fn set_bound_in_binder(uses: &Uses, binder: &mut Binder, ids: &mut Vec<BindingId>) {
    set_bound(uses, binder.annotation_mut());
    if let Some(id) = binding_id(binder.annotation()) {
        ids.push(id);
    }
    match binder {
        Binder::NullBinder { .. } | Binder::VarBinder { .. } => {}
        Binder::NamedBinder { binder: inner, .. } => set_bound_in_binder(uses, inner, ids),
        Binder::ConstructorBinder { binders, .. } => {
            for b in binders {
                set_bound_in_binder(uses, b, ids);
            }
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => {
                for b in items {
                    set_bound_in_binder(uses, b, ids);
                }
            }
            Literal::Object(fields) => {
                for (_, b) in fields {
                    set_bound_in_binder(uses, b, ids);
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

fn collect_blocked_ann(ann: &Ann, blocked: &mut Live) {
    if let Some(usage) = &ann.usage
        && let Some(binding) = &usage.binding_usage
        && binding.max_uses.is_none()
    {
        blocked.insert(binding.binding_id);
    }
}

fn collect_blocked_in_bind(bind: &Bind, blocked: &mut Live) {
    match bind {
        Bind::NonRec(binding) => {
            collect_blocked_ann(&binding.ann, blocked);
            collect_blocked_in_expr(&binding.expression, blocked);
        }
        Bind::Rec(bindings) => {
            for binding in bindings {
                collect_blocked_ann(&binding.ann, blocked);
                collect_blocked_in_expr(&binding.expression, blocked);
            }
        }
    }
}

fn collect_blocked_in_expr(expr: &Expr, blocked: &mut Live) {
    collect_blocked_ann(expr.annotation(), blocked);
    match expr {
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => {
                for item in items {
                    collect_blocked_in_expr(item, blocked);
                }
            }
            Literal::Object(fields) => {
                for (_, item) in fields {
                    collect_blocked_in_expr(item, blocked);
                }
            }
            Literal::Int(_)
            | Literal::Number(_)
            | Literal::String(_)
            | Literal::Char(_)
            | Literal::Boolean(_) => {}
        },
        Expr::Constructor { .. } | Expr::Var { .. } => {}
        Expr::Accessor { expression, .. } | Expr::TypeApp { expression, .. } => {
            collect_blocked_in_expr(expression, blocked);
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            collect_blocked_in_expr(expression, blocked);
            for (_, val) in updates {
                collect_blocked_in_expr(val, blocked);
            }
        }
        Expr::Abs { body, .. } => collect_blocked_in_expr(body, blocked),
        Expr::App { abstraction, argument, .. } => {
            collect_blocked_in_expr(abstraction, blocked);
            collect_blocked_in_expr(argument, blocked);
        }
        Expr::Case { expressions, alternatives, .. } => {
            for e in expressions {
                collect_blocked_in_expr(e, blocked);
            }
            for alt in alternatives {
                for b in &alt.binders {
                    collect_blocked_in_binder(b, blocked);
                }
                match &alt.result {
                    CaseResult::Unguarded(e) => collect_blocked_in_expr(e, blocked),
                    CaseResult::Guarded(guards) => {
                        for g in guards {
                            collect_blocked_in_expr(&g.guard, blocked);
                            collect_blocked_in_expr(&g.expression, blocked);
                        }
                    }
                }
            }
        }
        Expr::Let { binds, expression, .. } => {
            for bind in binds {
                collect_blocked_in_bind(bind, blocked);
            }
            collect_blocked_in_expr(expression, blocked);
        }
    }
}

fn collect_blocked_in_binder(binder: &Binder, blocked: &mut Live) {
    collect_blocked_ann(binder.annotation(), blocked);
    match binder {
        Binder::NullBinder { .. } | Binder::VarBinder { .. } => {}
        Binder::NamedBinder { binder: inner, .. } => collect_blocked_in_binder(inner, blocked),
        Binder::ConstructorBinder { binders, .. } => {
            for b in binders {
                collect_blocked_in_binder(b, blocked);
            }
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => {
                for b in items {
                    collect_blocked_in_binder(b, blocked);
                }
            }
            Literal::Object(fields) => {
                for (_, b) in fields {
                    collect_blocked_in_binder(b, blocked);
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

fn last_top_bind(blocked: &Live, bind: &mut Bind) {
    match bind {
        Bind::NonRec(binding) => {
            let _ = last_expr(blocked, Live::new(), &mut binding.expression);
        }
        Bind::Rec(bindings) => {
            for binding in bindings {
                let _ = last_expr(blocked, Live::new(), &mut binding.expression);
            }
        }
    }
}

fn last_expr(blocked: &Live, mut after: Live, expr: &mut Expr) -> Live {
    match expr {
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => last_exprs(blocked, after, items),
            Literal::Object(fields) => {
                for (_, val) in fields.iter_mut().rev() {
                    after = last_expr(blocked, after, val);
                }
                after
            }
            Literal::Int(_)
            | Literal::Number(_)
            | Literal::String(_)
            | Literal::Char(_)
            | Literal::Boolean(_) => after,
        },
        Expr::Constructor { .. } => after,
        Expr::Accessor { expression, .. } | Expr::TypeApp { expression, .. } => {
            last_expr(blocked, after, expression)
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            for (_, val) in updates.iter_mut().rev() {
                after = last_expr(blocked, after, val);
            }
            last_expr(blocked, after, expression)
        }
        Expr::Abs { ann, body, .. } => {
            let mut before_body = last_expr(blocked, Live::new(), body);
            if let Some(key) = binding_id(ann) {
                before_body.remove(&key);
            }
            after.extend(before_body);
            after
        }
        Expr::App { abstraction, argument, .. } => {
            let before_x = last_expr(blocked, after, argument);
            last_expr(blocked, before_x, abstraction)
        }
        Expr::Var { ann, .. } => {
            if let Some(usage) = ann.usage.as_mut()
                && let Some(var_use) = usage.variable_use.as_mut()
            {
                let key = var_use.binding_id;
                let proof = if after.contains(&key) || blocked.contains(&key) {
                    LastLocalUse::UnknownLastLocalUse
                } else {
                    LastLocalUse::ProvenLastLocalUse
                };
                var_use.last_local_use = proof;
                after.insert(key);
            }
            after
        }
        Expr::Case { expressions, alternatives, .. } => {
            let before_alts = last_alts(blocked, &after, alternatives);
            last_exprs(blocked, before_alts, expressions)
        }
        Expr::Let { binds, expression, .. } => {
            let before_body = last_expr(blocked, after, expression);
            last_binds(blocked, before_body, binds)
        }
    }
}

fn last_exprs(blocked: &Live, mut after: Live, exprs: &mut [Expr]) -> Live {
    for expr in exprs.iter_mut().rev() {
        after = last_expr(blocked, after, expr);
    }
    after
}

fn last_alts(blocked: &Live, after: &Live, alts: &mut [CaseAlternative]) -> Live {
    let mut fallback = after.clone();
    for alt in alts.iter_mut().rev() {
        let mut before_result = match &mut alt.result {
            CaseResult::Unguarded(e) => last_expr(blocked, after.clone(), e),
            CaseResult::Guarded(guards) => {
                let mut next = fallback.clone();
                for GuardedExpr { guard, expression } in guards.iter_mut().rev() {
                    let before_body = last_expr(blocked, after.clone(), expression);
                    let mut guard_after = before_body;
                    guard_after.extend(next.iter().copied());
                    next = last_expr(blocked, guard_after, guard);
                }
                next
            }
        };
        let mut pat_ids = Vec::new();
        for binder in &alt.binders {
            collect_pattern_ids(binder, &mut pat_ids);
        }
        for id in pat_ids {
            before_result.remove(&id);
        }
        fallback.extend(before_result);
    }
    fallback
}

fn last_binds(blocked: &Live, mut after: Live, binds: &mut [Bind]) -> Live {
    for bind in binds.iter_mut().rev() {
        match bind {
            Bind::NonRec(binding) => {
                if let Some(key) = binding_id(&binding.ann) {
                    after.remove(&key);
                }
                after = last_expr(blocked, after, &mut binding.expression);
            }
            Bind::Rec(bindings) => {
                let mut ids = Vec::new();
                for binding in bindings.iter() {
                    if let Some(key) = binding_id(&binding.ann) {
                        ids.push(key);
                    }
                }
                let mut rec_blocked = blocked.clone();
                let mut rec_after = after;
                for &id in &ids {
                    rec_blocked.insert(id);
                    rec_after.insert(id);
                }
                for binding in bindings.iter_mut().rev() {
                    rec_after = last_expr(&rec_blocked, rec_after, &mut binding.expression);
                }
                for id in ids {
                    rec_after.remove(&id);
                }
                after = rec_after;
            }
        }
    }
    after
}

fn collect_pattern_ids(binder: &Binder, out: &mut Vec<BindingId>) {
    if let Some(id) = binding_id(binder.annotation()) {
        out.push(id);
    }
    match binder {
        Binder::NullBinder { .. } | Binder::VarBinder { .. } => {}
        Binder::NamedBinder { binder: inner, .. } => collect_pattern_ids(inner, out),
        Binder::ConstructorBinder { binders, .. } => {
            for b in binders {
                collect_pattern_ids(b, out);
            }
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => {
                for b in items {
                    collect_pattern_ids(b, out);
                }
            }
            Literal::Object(fields) => {
                for (_, b) in fields {
                    collect_pattern_ids(b, out);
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
