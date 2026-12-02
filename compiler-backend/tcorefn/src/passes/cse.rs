use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;
use smol_str::{SmolStr, format_smolstr};

use crate::ast::{
    Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal, Module,
    SourceSpan,
};
use crate::meta::Meta;
use crate::types::{ModuleName, Qualified, QualifiedBy, SourcePos};

const CSE_SENTINEL_PREFIX: &str = "\0cse$";

pub fn is_cse_sentinel(ident: &str) -> bool {
    ident.starts_with(CSE_SENTINEL_PREFIX)
}

pub fn cse_sentinel_hint(ident: &str) -> Option<&str> {
    let rest = ident.strip_prefix(CSE_SENTINEL_PREFIX)?;
    let (_, hint) = rest.split_once('$')?;
    Some(hint)
}

fn make_cse_sentinel(id: u32, hint: &str) -> SmolStr {
    format_smolstr!("{CSE_SENTINEL_PREFIX}{id}${hint}")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindingType {
    NonRecursive,
    Recursive,
}

#[derive(Default)]
struct CseSummary {
    scopes_used: BTreeSet<usize>,
    no_float_within: Option<usize>,
    plurality: FxHashMap<SmolStr, bool>,
    new_bindings: BTreeMap<usize, Vec<(SmolStr, FxHashMap<SmolStr, bool>, Expr)>>,
    to_be_reinlined: FxHashMap<SmolStr, Expr>,
}

impl CseSummary {
    fn merge(&mut self, other: CseSummary) {
        self.scopes_used.extend(other.scopes_used);
        self.no_float_within = match (self.no_float_within, other.no_float_within) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        merge_plurality(&mut self.plurality, other.plurality);
        for (depth, mut binds) in other.new_bindings {
            self.new_bindings.entry(depth).or_default().append(&mut binds);
        }
        self.to_be_reinlined.extend(other.to_be_reinlined);
    }

    fn filter_to_depth(&mut self, d: usize) {
        self.scopes_used.retain(|&s| s < d);
        if let Some(m) = self.no_float_within
            && m >= d
        {
            self.no_float_within = None;
        }
    }

    fn enter_abs(&mut self) {
        for plural in self.plurality.values_mut() {
            *plural = true;
        }
    }
}

fn merge_plurality(target: &mut FxHashMap<SmolStr, bool>, other: FxHashMap<SmolStr, bool>) {
    for (k, v) in other {
        match target.get_mut(&k) {
            Some(existing) => {
                *existing = true;
            }
            None => {
                target.insert(k, v);
            }
        }
    }
}

#[derive(Clone)]
struct CseEnv {
    module_name: ModuleName,
    depth: usize,
    deepest_top_level_scope: usize,
    bound: FxHashMap<SmolStr, (usize, BindingType)>,
}

impl CseEnv {
    fn new(module_name: ModuleName) -> CseEnv {
        CseEnv {
            module_name,
            depth: 0,
            deepest_top_level_scope: 0,
            bound: FxHashMap::default(),
        }
    }

    fn deeper(&self, is_top_level: bool) -> CseEnv {
        let depth = self.depth + 1;
        CseEnv {
            module_name: self.module_name.clone(),
            depth,
            deepest_top_level_scope: if is_top_level { depth } else { self.deepest_top_level_scope },
            bound: self.bound.clone(),
        }
    }

    fn with_bound(&self, idents: &[SmolStr], depth: usize, bt: BindingType) -> CseEnv {
        let mut next = self.clone();
        for ident in idents {
            next.bound.insert(SmolStr::clone(ident), (depth, bt));
        }
        next
    }
}

#[derive(Default)]
struct CseState {
    expr_table: BTreeMap<usize, FxHashMap<Expr, SmolStr>>,
    next_id: u32,
}

impl CseState {
    fn generate_ident_for(&mut self, depth: usize, key: Expr, expr: &Expr) -> (bool, SmolStr) {
        let table = self.expr_table.entry(depth).or_default();
        if let Some(existing) = table.get(&key) {
            return (false, SmolStr::clone(existing));
        }
        let id = self.next_id;
        self.next_id += 1;
        let hint = name_hint(expr);
        let ident = make_cse_sentinel(id, &hint);
        table.insert(key, SmolStr::clone(&ident));
        (true, ident)
    }
}

pub fn optimize_common_subexpressions(mut module: Module) -> Module {
    let env = CseEnv::new(module.module_name.clone());
    let mut state = CseState::default();
    let decls = std::mem::take(&mut module.decls);

    let (decls_inner, summary_inner) = handle_binds(true, &env, &mut state, decls, |_, _| {
        ((), CseSummary::default())
    });
    let ((top_floats, (decls_after, ())), summary) =
        get_new_binds(&env, &mut state, decls_inner, summary_inner);

    let mut all_decls = top_floats;
    all_decls.extend(decls_after);

    if !summary.to_be_reinlined.is_empty() {
        all_decls = replace_locals(&summary.to_be_reinlined, all_decls);
    }

    module.decls = all_decls;
    module
}

fn generated_ann(ann: &Ann) -> Ann {
    Ann {
        source_span: SourceSpan::empty(),
        comments: Vec::new(),
        expr_type: ann.expr_type.clone(),
        meta: None,
        usage: None,
    }
}

fn to_cse_ann(ann: &Ann) -> Ann {
    Ann {
        source_span: SourceSpan::empty(),
        comments: Vec::new(),
        expr_type: ann.expr_type.clone(),
        meta: ann.meta.clone(),
        usage: None,
    }
}

fn to_cse_key_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::Literal { ann, value } => Expr::Literal {
            ann: to_cse_ann(ann),
            value: match value {
                Literal::Int(v) => Literal::Int(*v),
                Literal::Number(v) => Literal::Number(*v),
                Literal::String(v) => Literal::String(v.clone()),
                Literal::Char(v) => Literal::Char(*v),
                Literal::Boolean(v) => Literal::Boolean(*v),
                Literal::Array(items) => {
                    Literal::Array(items.iter().map(to_cse_key_expr).collect())
                }
                Literal::Object(fields) => Literal::Object(
                    fields.iter().map(|(k, v)| (k.clone(), to_cse_key_expr(v))).collect(),
                ),
            },
        },
        Expr::Constructor { ann, type_name, constructor_name, fields } => Expr::Constructor {
            ann: to_cse_ann(ann),
            type_name: SmolStr::clone(type_name),
            constructor_name: SmolStr::clone(constructor_name),
            fields: fields.clone(),
        },
        Expr::Accessor { ann, field_name, expression } => Expr::Accessor {
            ann: to_cse_ann(ann),
            field_name: field_name.clone(),
            expression: Box::new(to_cse_key_expr(expression)),
        },
        Expr::ObjectUpdate { ann, expression, copy, updates } => Expr::ObjectUpdate {
            ann: to_cse_ann(ann),
            expression: Box::new(to_cse_key_expr(expression)),
            copy: copy.clone(),
            updates: updates.iter().map(|(k, v)| (k.clone(), to_cse_key_expr(v))).collect(),
        },
        Expr::Abs { ann, argument, body } => Expr::Abs {
            ann: to_cse_ann(ann),
            argument: SmolStr::clone(argument),
            body: Box::new(to_cse_key_expr(body)),
        },
        Expr::App { ann, abstraction, argument } => Expr::App {
            ann: to_cse_ann(ann),
            abstraction: Box::new(to_cse_key_expr(abstraction)),
            argument: Box::new(to_cse_key_expr(argument)),
        },
        Expr::Var { ann, value } => {
            Expr::Var { ann: to_cse_ann(ann), value: value.clone() }
        }
        Expr::Case { ann, expressions, alternatives } => Expr::Case {
            ann: to_cse_ann(ann),
            expressions: expressions.iter().map(to_cse_key_expr).collect(),
            alternatives: alternatives.iter().map(to_cse_key_alt).collect(),
        },
        Expr::Let { ann, binds, expression } => Expr::Let {
            ann: to_cse_ann(ann),
            binds: binds.iter().map(to_cse_key_bind).collect(),
            expression: Box::new(to_cse_key_expr(expression)),
        },
        Expr::TypeApp { ann, expression, type_argument } => Expr::TypeApp {
            ann: to_cse_ann(ann),
            expression: Box::new(to_cse_key_expr(expression)),
            type_argument: type_argument.clone(),
        },
    }
}

fn to_cse_key_bind(bind: &Bind) -> Bind {
    match bind {
        Bind::NonRec(b) => Bind::NonRec(Binding {
            ann: to_cse_ann(&b.ann),
            identifier: SmolStr::clone(&b.identifier),
            expression: to_cse_key_expr(&b.expression),
        }),
        Bind::Rec(bs) => Bind::Rec(
            bs.iter()
                .map(|b| Binding {
                    ann: to_cse_ann(&b.ann),
                    identifier: SmolStr::clone(&b.identifier),
                    expression: to_cse_key_expr(&b.expression),
                })
                .collect(),
        ),
    }
}

fn to_cse_key_alt(alt: &CaseAlternative) -> CaseAlternative {
    CaseAlternative {
        binders: alt.binders.iter().map(to_cse_key_binder).collect(),
        result: match &alt.result {
            CaseResult::Unguarded(e) => CaseResult::Unguarded(to_cse_key_expr(e)),
            CaseResult::Guarded(gs) => CaseResult::Guarded(
                gs.iter()
                    .map(|GuardedExpr { guard, expression }| GuardedExpr {
                        guard: to_cse_key_expr(guard),
                        expression: to_cse_key_expr(expression),
                    })
                    .collect(),
            ),
        },
    }
}

fn to_cse_key_binder(binder: &Binder) -> Binder {
    match binder {
        Binder::NullBinder { ann } => Binder::NullBinder { ann: to_cse_ann(ann) },
        Binder::VarBinder { ann, identifier } => Binder::VarBinder {
            ann: to_cse_ann(ann),
            identifier: SmolStr::clone(identifier),
        },
        Binder::NamedBinder { ann, identifier, binder: inner } => Binder::NamedBinder {
            ann: to_cse_ann(ann),
            identifier: SmolStr::clone(identifier),
            binder: Box::new(to_cse_key_binder(inner)),
        },
        Binder::ConstructorBinder { ann, type_name, constructor_name, binders } => {
            Binder::ConstructorBinder {
                ann: to_cse_ann(ann),
                type_name: type_name.clone(),
                constructor_name: constructor_name.clone(),
                binders: binders.iter().map(to_cse_key_binder).collect(),
            }
        }
        Binder::LiteralBinder { ann, literal } => Binder::LiteralBinder {
            ann: to_cse_ann(ann),
            literal: match literal {
                Literal::Int(v) => Literal::Int(*v),
                Literal::Number(v) => Literal::Number(*v),
                Literal::String(v) => Literal::String(v.clone()),
                Literal::Char(v) => Literal::Char(*v),
                Literal::Boolean(v) => Literal::Boolean(*v),
                Literal::Array(items) => {
                    Literal::Array(items.iter().map(to_cse_key_binder).collect())
                }
                Literal::Object(fields) => Literal::Object(
                    fields.iter().map(|(k, v)| (k.clone(), to_cse_key_binder(v))).collect(),
                ),
            },
        },
    }
}

fn name_hint(expr: &Expr) -> SmolStr {
    match expr {
        Expr::App { abstraction, argument, .. } => {
            if let Expr::Var { value, .. } = abstraction.as_ref()
                && let QualifiedBy::ModuleName(mn) = &value.qualifier
                && mn.segments().len() == 2
                && mn.segments()[0] == "Data"
                && mn.segments()[1] == "Symbol"
                && value.identifier == "IsSymbol$Dict"
                && let Expr::Literal { value: Literal::Object(fields), .. } = argument.as_ref()
                && fields.len() == 1
                && let Expr::Abs { body, .. } = &fields[0].1
                && let Expr::Literal { value: Literal::String(ps_str), .. } = body.as_ref()
                && let Some(decoded) = ps_str.decode_utf8()
            {
                return format_smolstr!("{decoded}IsSymbol");
            }
            name_hint(abstraction)
        }
        Expr::Var { value, .. } => {
            if let Some(hint) = cse_sentinel_hint(value.identifier.as_str()) {
                SmolStr::new(hint)
            } else {
                SmolStr::clone(&value.identifier)
            }
        }
        Expr::Accessor { field_name, .. } => field_name
            .decode_utf8()
            .map(SmolStr::from)
            .unwrap_or_else(|| SmolStr::new("ref")),
        Expr::TypeApp { expression, .. } => name_hint(expression),
        _ => SmolStr::new("ref"),
    }
}

fn should_float_expr(expr: &Expr) -> bool {
    match expr {
        Expr::App { ann, abstraction, .. } => {
            matches!(ann.meta, Some(Meta::IsSyntheticApp)) && is_simple(abstraction)
        }
        _ => false,
    }
}

fn is_synthesized_dict_app(expr: &Expr) -> bool {
    let Expr::App { abstraction, argument, .. } = expr else {
        return false;
    };
    let Expr::Var { value, .. } = abstraction.as_ref() else {
        return false;
    };
    let QualifiedBy::ModuleName(mn) = &value.qualifier else {
        return false;
    };
    let Expr::Literal { value: Literal::Object(_), .. } = argument.as_ref() else {
        return false;
    };
    let segs = mn.segments();
    (segs.len() == 2
        && segs[0] == "Data"
        && segs[1] == "Symbol"
        && value.identifier == "IsSymbol$Dict")
        || (segs.len() == 2
            && segs[0] == "Data"
            && segs[1] == "Reflectable"
            && value.identifier == "Reflectable$Dict")
}

fn is_simple(expr: &Expr) -> bool {
    match expr {
        Expr::Var { .. } => true,
        Expr::Accessor { expression, .. } | Expr::TypeApp { expression, .. } => {
            is_simple(expression)
        }
        _ => false,
    }
}

fn float_expr(
    env: &CseEnv,
    state: &mut CseState,
    expr: Expr,
    mut summary: CseSummary,
) -> (Expr, CseSummary) {
    if summary.no_float_within.is_some() {
        return (expr, summary);
    }
    let deepest_scope = summary.scopes_used.iter().next_back().copied().unwrap_or(0);
    let key = to_cse_key_expr(&expr);
    let (is_new, ident) = state.generate_ident_for(deepest_scope, key, &expr);
    let qualifier = if deepest_scope > env.deepest_top_level_scope {
        QualifiedBy::SourcePos(SourcePos::zero())
    } else {
        QualifiedBy::ModuleName(env.module_name.clone())
    };
    let ann = generated_ann(expr.annotation());
    if is_new {
        let old_plurality = std::mem::take(&mut summary.plurality);
        summary
            .new_bindings
            .entry(deepest_scope)
            .or_default()
            .push((SmolStr::clone(&ident), old_plurality, expr));
    }
    summary.plurality.clear();
    summary.plurality.insert(SmolStr::clone(&ident), false);
    let var_expr = Expr::Var { ann, value: Qualified { qualifier, identifier: ident } };
    (var_expr, summary)
}

fn get_new_binds<A>(
    env: &CseEnv,
    state: &mut CseState,
    value: A,
    mut summary: CseSummary,
) -> ((Vec<Bind>, A), CseSummary) {
    let d = env.depth;
    state.expr_table.remove(&d);
    let floated_here = summary.new_bindings.remove(&d).unwrap_or_default();
    let mut binds = Vec::new();
    for (ident, p, e) in floated_here.into_iter().rev() {
        let is_plural = summary.plurality.get(&ident).copied().unwrap_or(false)
            || (d <= env.deepest_top_level_scope && is_synthesized_dict_app(&e));
        merge_plurality(&mut summary.plurality, p);
        if is_plural {
            let ann = generated_ann(e.annotation());
            binds.push(Bind::NonRec(Binding { ann, identifier: ident, expression: e }));
        } else {
            summary.to_be_reinlined.insert(ident, e);
        }
    }
    binds.reverse();
    ((binds, value), summary)
}

fn handle_and_wrap_expr(env: &CseEnv, state: &mut CseState, expr: Expr) -> (Expr, CseSummary) {
    let (expr, summary) = handle_expr(env, state, expr);
    let ((mut binds, expr), summary) = get_new_binds(env, state, expr, summary);
    if binds.is_empty() {
        return (expr, summary);
    }
    let wrapped = match expr {
        Expr::Let { ann, binds: existing, expression } => {
            binds.extend(existing);
            Expr::Let { ann, binds, expression }
        }
        other => {
            let ann = generated_ann(other.annotation());
            Expr::Let { ann, binds, expression: Box::new(other) }
        }
    };
    (wrapped, summary)
}

fn summarize_name(env: &CseEnv, qname: &Qualified) -> CseSummary {
    let matches_module = match &qname.qualifier {
        QualifiedBy::SourcePos(_) => true,
        QualifiedBy::ModuleName(mn) => *mn == env.module_name,
    };
    let (s, bt) = if matches_module {
        env.bound
            .get(&qname.identifier)
            .copied()
            .unwrap_or((0, BindingType::NonRecursive))
    } else {
        (0, BindingType::NonRecursive)
    };
    let mut summary = CseSummary::default();
    summary.scopes_used.insert(s);
    if bt == BindingType::Recursive {
        summary.no_float_within = Some(s);
    }
    summary
}

fn idents_from_binders(binders: &[Binder]) -> Vec<SmolStr> {
    let mut out = Vec::new();
    for binder in binders {
        collect_idents_from_binder(binder, &mut out);
    }
    out
}

fn collect_idents_from_binder(binder: &Binder, out: &mut Vec<SmolStr>) {
    match binder {
        Binder::VarBinder { identifier, .. } => out.push(SmolStr::clone(identifier)),
        Binder::NamedBinder { identifier, binder: inner, .. } => {
            out.push(SmolStr::clone(identifier));
            collect_idents_from_binder(inner, out);
        }
        Binder::ConstructorBinder { binders, .. } => {
            for b in binders {
                collect_idents_from_binder(b, out);
            }
        }
        Binder::LiteralBinder { literal, .. } => match literal {
            Literal::Array(items) => {
                for b in items {
                    collect_idents_from_binder(b, out);
                }
            }
            Literal::Object(fields) => {
                for (_, b) in fields {
                    collect_idents_from_binder(b, out);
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

fn handle_expr(env: &CseEnv, state: &mut CseState, expr: Expr) -> (Expr, CseSummary) {
    let (result_expr, summary) = match expr {
        Expr::Abs { ann, argument, body } => {
            let child_env = env.deeper(false);
            let child_depth = child_env.depth;
            let bound_env = child_env.with_bound(
                std::slice::from_ref(&argument),
                child_depth,
                BindingType::NonRecursive,
            );
            let (body_expr, mut s) = handle_and_wrap_expr(&bound_env, state, *body);
            s.filter_to_depth(child_depth);
            s.enter_abs();
            (Expr::Abs { ann, argument, body: Box::new(body_expr) }, s)
        }
        Expr::Var { ann, value } => {
            let s = summarize_name(env, &value);
            (Expr::Var { ann, value }, s)
        }
        Expr::Let { ann, binds, expression } => {
            let ((binds, expr), s) = handle_binds(false, env, state, binds, |e, st| {
                handle_expr(e, st, *expression)
            });
            (Expr::Let { ann, binds, expression: Box::new(expr) }, s)
        }
        Expr::Literal { ann, value } => {
            let mut total = CseSummary::default();
            let value = match value {
                Literal::Array(items) => {
                    let mut out = Vec::with_capacity(items.len());
                    for item in items {
                        let (item, s) = handle_expr(env, state, item);
                        total.merge(s);
                        out.push(item);
                    }
                    Literal::Array(out)
                }
                Literal::Object(fields) => {
                    let mut out = Vec::with_capacity(fields.len());
                    for (k, v) in fields {
                        let (v, s) = handle_expr(env, state, v);
                        total.merge(s);
                        out.push((k, v));
                    }
                    Literal::Object(out)
                }
                other => other,
            };
            (Expr::Literal { ann, value }, total)
        }
        Expr::Constructor { .. } => (expr, CseSummary::default()),
        Expr::Accessor { ann, field_name, expression } => {
            let (expression, s) = handle_expr(env, state, *expression);
            (Expr::Accessor { ann, field_name, expression: Box::new(expression) }, s)
        }
        Expr::ObjectUpdate { ann, expression, copy, updates } => {
            let (expression, mut total) = handle_expr(env, state, *expression);
            let mut out = Vec::with_capacity(updates.len());
            for (k, v) in updates {
                let (v, s) = handle_expr(env, state, v);
                total.merge(s);
                out.push((k, v));
            }
            (
                Expr::ObjectUpdate { ann, expression: Box::new(expression), copy, updates: out },
                total,
            )
        }
        Expr::App { ann, abstraction, argument } => {
            let (abstraction, mut total) = handle_expr(env, state, *abstraction);
            let (argument, s) = handle_expr(env, state, *argument);
            total.merge(s);
            (
                Expr::App {
                    ann,
                    abstraction: Box::new(abstraction),
                    argument: Box::new(argument),
                },
                total,
            )
        }
        Expr::Case { ann, expressions, alternatives } => {
            let mut total = CseSummary::default();
            let mut exprs = Vec::with_capacity(expressions.len());
            for e in expressions {
                let (e, s) = handle_expr(env, state, e);
                total.merge(s);
                exprs.push(e);
            }
            let mut alts = Vec::with_capacity(alternatives.len());
            for alt in alternatives {
                let (alt, s) = handle_case_alternative(env, state, alt);
                total.merge(s);
                alts.push(alt);
            }
            (Expr::Case { ann, expressions: exprs, alternatives: alts }, total)
        }
        Expr::TypeApp { ann, expression, type_argument } => {
            let (expression, s) = handle_expr(env, state, *expression);
            (Expr::TypeApp { ann, expression: Box::new(expression), type_argument }, s)
        }
    };

    if should_float_expr(&result_expr) {
        float_expr(env, state, result_expr, summary)
    } else {
        (result_expr, summary)
    }
}

fn handle_case_alternative(
    env: &CseEnv,
    state: &mut CseState,
    alt: CaseAlternative,
) -> (CaseAlternative, CseSummary) {
    let idents = idents_from_binders(&alt.binders);
    let child_env = env.deeper(false);
    let child_depth = child_env.depth;
    let bound_env = child_env.with_bound(&idents, child_depth, BindingType::NonRecursive);
    let (result, mut s) = match alt.result {
        CaseResult::Unguarded(e) => {
            let (e, s) = handle_and_wrap_expr(&bound_env, state, e);
            (CaseResult::Unguarded(e), s)
        }
        CaseResult::Guarded(guards) => {
            let mut total = CseSummary::default();
            let mut out = Vec::with_capacity(guards.len());
            for GuardedExpr { guard, expression } in guards {
                let (guard, s1) = handle_and_wrap_expr(&bound_env, state, guard);
                total.merge(s1);
                let (expression, s2) = handle_and_wrap_expr(&bound_env, state, expression);
                total.merge(s2);
                out.push(GuardedExpr { guard, expression });
            }
            (CaseResult::Guarded(out), total)
        }
    };
    s.filter_to_depth(child_depth);
    (CaseAlternative { binders: alt.binders, result }, s)
}

enum BindFrame {
    NonRec {
        binding: Binding,
        rhs_summary: CseSummary,
        bound_env: CseEnv,
        child_depth: usize,
    },
    Rec {
        bindings: Vec<Binding>,
        rhs_summary: CseSummary,
        nonrec_env: CseEnv,
        child_depth: usize,
    },
}

fn handle_binds<A, F>(
    is_top_level: bool,
    env: &CseEnv,
    state: &mut CseState,
    binds: Vec<Bind>,
    inner: F,
) -> ((Vec<Bind>, A), CseSummary)
where
    F: FnOnce(&CseEnv, &mut CseState) -> (A, CseSummary),
{
    let mut frames = Vec::with_capacity(binds.len());
    let mut current_env = env.clone();

    for bind in binds {
        match bind {
            Bind::NonRec(mut binding) => {
                let (expr, rhs_summary) = handle_expr(&current_env, state, binding.expression);
                binding.expression = expr;
                let child_env = current_env.deeper(is_top_level);
                let child_depth = child_env.depth;
                let bound_env = child_env.with_bound(
                    std::slice::from_ref(&binding.identifier),
                    child_depth,
                    BindingType::NonRecursive,
                );
                current_env = bound_env.clone();
                frames.push(BindFrame::NonRec { binding, rhs_summary, bound_env, child_depth });
            }
            Bind::Rec(bindings) => {
                let child_env = current_env.deeper(is_top_level);
                let child_depth = child_env.depth;
                let idents: Vec<SmolStr> =
                    bindings.iter().map(|b| SmolStr::clone(&b.identifier)).collect();
                let rec_env = child_env.with_bound(&idents, child_depth, BindingType::Recursive);

                let mut rhs_summary = CseSummary::default();
                let mut new_bindings = Vec::with_capacity(bindings.len());
                for mut b in bindings {
                    let (expr, s) = handle_expr(&rec_env, state, b.expression);
                    rhs_summary.merge(s);
                    b.expression = expr;
                    new_bindings.push(b);
                }

                let nonrec_env =
                    child_env.with_bound(&idents, child_depth, BindingType::NonRecursive);
                current_env = nonrec_env.clone();
                frames.push(BindFrame::Rec {
                    bindings: new_bindings,
                    rhs_summary,
                    nonrec_env,
                    child_depth,
                });
            }
        }
    }

    let (a, mut acc_summary) = inner(&current_env, state);
    let mut rev_chunks: Vec<Vec<Bind>> = Vec::with_capacity(frames.len());

    for frame in frames.into_iter().rev() {
        match frame {
            BindFrame::NonRec { binding, mut rhs_summary, bound_env, child_depth } => {
                let ((floated, ()), mut s2) = get_new_binds(&bound_env, state, (), acc_summary);
                s2.filter_to_depth(child_depth);
                rhs_summary.merge(s2);
                acc_summary = rhs_summary;

                let mut chunk = Vec::with_capacity(1 + floated.len());
                chunk.push(Bind::NonRec(binding));
                chunk.extend(floated);
                rev_chunks.push(chunk);
            }
            BindFrame::Rec { bindings, mut rhs_summary, nonrec_env, child_depth } => {
                let ((floated, ()), s2) = get_new_binds(&nonrec_env, state, (), acc_summary);
                rhs_summary.merge(s2);
                rhs_summary.filter_to_depth(child_depth);
                acc_summary = rhs_summary;

                let mut chunk = Vec::with_capacity(1 + floated.len());
                chunk.push(Bind::Rec(bindings));
                chunk.extend(floated);
                rev_chunks.push(chunk);
            }
        }
    }

    let total_len: usize = rev_chunks.iter().map(Vec::len).sum();
    let mut out = Vec::with_capacity(total_len);
    for chunk in rev_chunks.into_iter().rev() {
        out.extend(chunk);
    }

    ((out, a), acc_summary)
}

fn replace_locals(map: &FxHashMap<SmolStr, Expr>, binds: Vec<Bind>) -> Vec<Bind> {
    binds.into_iter().map(|b| replace_locals_bind(map, b)).collect()
}

fn replace_locals_bind(map: &FxHashMap<SmolStr, Expr>, bind: Bind) -> Bind {
    match bind {
        Bind::NonRec(mut b) => {
            b.expression = replace_locals_expr(map, b.expression);
            Bind::NonRec(b)
        }
        Bind::Rec(bs) => Bind::Rec(
            bs.into_iter()
                .map(|mut b| {
                    b.expression = replace_locals_expr(map, b.expression);
                    b
                })
                .collect(),
        ),
    }
}

fn replace_locals_expr(map: &FxHashMap<SmolStr, Expr>, expr: Expr) -> Expr {
    match expr {
        Expr::Var { ann, value } => {
            if let Some(replacement) = map.get(&value.identifier) {
                replace_locals_expr(map, replacement.clone())
            } else {
                Expr::Var { ann, value }
            }
        }
        Expr::Literal { ann, value } => Expr::Literal {
            ann,
            value: match value {
                Literal::Array(items) => Literal::Array(
                    items.into_iter().map(|e| replace_locals_expr(map, e)).collect(),
                ),
                Literal::Object(fields) => Literal::Object(
                    fields.into_iter().map(|(k, v)| (k, replace_locals_expr(map, v))).collect(),
                ),
                other => other,
            },
        },
        Expr::Constructor { .. } => expr,
        Expr::Accessor { ann, field_name, expression } => Expr::Accessor {
            ann,
            field_name,
            expression: Box::new(replace_locals_expr(map, *expression)),
        },
        Expr::ObjectUpdate { ann, expression, copy, updates } => Expr::ObjectUpdate {
            ann,
            expression: Box::new(replace_locals_expr(map, *expression)),
            copy,
            updates: updates
                .into_iter()
                .map(|(k, v)| (k, replace_locals_expr(map, v)))
                .collect(),
        },
        Expr::Abs { ann, argument, body } => {
            Expr::Abs { ann, argument, body: Box::new(replace_locals_expr(map, *body)) }
        }
        Expr::App { ann, abstraction, argument } => Expr::App {
            ann,
            abstraction: Box::new(replace_locals_expr(map, *abstraction)),
            argument: Box::new(replace_locals_expr(map, *argument)),
        },
        Expr::Case { ann, expressions, alternatives } => Expr::Case {
            ann,
            expressions: expressions
                .into_iter()
                .map(|e| replace_locals_expr(map, e))
                .collect(),
            alternatives: alternatives
                .into_iter()
                .map(|alt| CaseAlternative {
                    binders: alt.binders,
                    result: match alt.result {
                        CaseResult::Unguarded(e) => {
                            CaseResult::Unguarded(replace_locals_expr(map, e))
                        }
                        CaseResult::Guarded(guards) => CaseResult::Guarded(
                            guards
                                .into_iter()
                                .map(|GuardedExpr { guard, expression }| GuardedExpr {
                                    guard: replace_locals_expr(map, guard),
                                    expression: replace_locals_expr(map, expression),
                                })
                                .collect(),
                        ),
                    },
                })
                .collect(),
        },
        Expr::Let { ann, binds, expression } => Expr::Let {
            ann,
            binds: replace_locals(map, binds),
            expression: Box::new(replace_locals_expr(map, *expression)),
        },
        Expr::TypeApp { ann, expression, type_argument } => Expr::TypeApp {
            ann,
            expression: Box::new(replace_locals_expr(map, *expression)),
            type_argument,
        },
    }
}
