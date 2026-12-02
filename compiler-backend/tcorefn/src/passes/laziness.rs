use std::collections::BTreeMap;

use smol_str::{SmolStr, format_smolstr};

use crate::ast::{
    Ann, Bind, Binding, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal, SourceSpan,
};
use crate::meta::Meta;
use crate::ps_string::PsString;
use crate::types::{CoreFnType, ModuleName, Qualified, QualifiedBy};

type RefMap = BTreeMap<usize, BTreeMap<usize, Option<usize>>>;

enum SpineItem {
    TypeArg(Ann, CoreFnType),
    ValArg(Ann, Expr),
}

enum RecursiveGroupItem {
    EagerBinding(Ann, Expr),
    LazyDefinition(Expr),
    LazyBinding(Ann),
}

pub fn apply_laziness_transform(
    module_name: &ModuleName,
    raw_items: Vec<Binding>,
) -> (Vec<Binding>, bool) {
    if raw_items.is_empty() {
        return (Vec::new(), false);
    }

    let mut by_name: BTreeMap<SmolStr, (Ann, Expr)> = BTreeMap::new();
    for b in raw_items {
        by_name.insert(b.identifier, (b.ann, b.expression));
    }

    let names: Vec<SmolStr> = by_name.keys().cloned().collect();
    let count = names.len();
    let mut name_to_idx: BTreeMap<SmolStr, usize> = BTreeMap::new();
    for (idx, name) in names.iter().enumerate() {
        name_to_idx.insert(SmolStr::clone(name), idx);
    }

    let mut items_by_idx: Vec<(Ann, Expr)> = by_name.into_values().collect();
    let mut refs_by_idx: Vec<RefMap> = Vec::with_capacity(count);
    for (_, expr) in &items_by_idx {
        refs_by_idx.push(find_references(module_name, &name_to_idx, expr));
    }

    let reachables_by_idx: Vec<Option<BTreeMap<usize, usize>>> = (0..count)
        .map(|i| search_reachable(count, i, &refs_by_idx))
        .collect();

    let mut graph_edges: Vec<Vec<usize>> = Vec::with_capacity(count);
    for reachable in &reachables_by_idx {
        match reachable {
            None => graph_edges.push((0..count).collect()),
            Some(map) => graph_edges.push(map.keys().copied().collect()),
        }
    }

    let sccs = tarjan_scc_laziness(count, &graph_edges);

    let mut replacements: BTreeMap<usize, BTreeMap<usize, Option<usize>>> = BTreeMap::new();
    let mut items: Vec<(SmolStr, RecursiveGroupItem)> = Vec::new();
    let mut slots: Vec<Option<(Ann, Expr)>> = items_by_idx.drain(..).map(Some).collect();

    for scc in sccs {
        let is_cyclic = scc.len() > 1
            || (scc.len() == 1 && graph_edges[scc[0]].contains(&scc[0]));
        if !is_cyclic {
            let idx = scc[0];
            let (ann, expr) = slots[idx].take().unwrap();
            items.push((SmolStr::clone(&names[idx]), RecursiveGroupItem::EagerBinding(ann, expr)));
        } else {
            let mut lazy_defs = Vec::with_capacity(scc.len());
            let mut lazy_binds = Vec::with_capacity(scc.len());
            for &idx in &scc {
                match &reachables_by_idx[idx] {
                    None => {
                        for target in 0..count {
                            replacements.entry(target).or_default().insert(idx, None);
                        }
                    }
                    Some(map) => {
                        for (&target, &max_force) in map {
                            merge_force_entry(
                                replacements.entry(target).or_default(),
                                idx,
                                Some(max_force),
                            );
                        }
                    }
                }
                let (ann, expr) = slots[idx].take().unwrap();
                lazy_defs.push((
                    SmolStr::clone(&names[idx]),
                    RecursiveGroupItem::LazyDefinition(expr),
                ));
                lazy_binds.push((
                    SmolStr::clone(&names[idx]),
                    RecursiveGroupItem::LazyBinding(ann),
                ));
            }
            items.extend(lazy_defs);
            items.extend(lazy_binds);
        }
    }

    let had_laziness = !replacements.is_empty();
    let mut replacements_by_name: BTreeMap<SmolStr, BTreeMap<SmolStr, Option<usize>>> =
        BTreeMap::new();
    for (target_idx, map) in replacements {
        let mut inner = BTreeMap::new();
        for (src_idx, force_opt) in map {
            inner.insert(SmolStr::clone(&names[src_idx]), force_opt);
        }
        replacements_by_name.insert(SmolStr::clone(&names[target_idx]), inner);
    }

    let mut out = Vec::with_capacity(items.len());
    for (ident, item) in items {
        let item = if let Some(rep_map) = replacements_by_name.get(&ident) {
            match item {
                RecursiveGroupItem::EagerBinding(ann, expr) => RecursiveGroupItem::EagerBinding(
                    ann,
                    rewrite_force_calls(module_name, rep_map, expr),
                ),
                RecursiveGroupItem::LazyDefinition(expr) => RecursiveGroupItem::LazyDefinition(
                    rewrite_force_calls(module_name, rep_map, expr),
                ),
                RecursiveGroupItem::LazyBinding(ann) => RecursiveGroupItem::LazyBinding(ann),
            }
        } else {
            item
        };
        out.push(from_rgi(module_name, ident, item));
    }

    (out, had_laziness)
}

fn merge_force_entry(
    map: &mut BTreeMap<usize, Option<usize>>,
    key: usize,
    force: Option<usize>,
) {
    match map.get_mut(&key) {
        Some(existing) => match (*existing, force) {
            (None, _) | (_, None) => *existing = None,
            (Some(a), Some(b)) => *existing = Some(a.max(b)),
        },
        None => {
            map.insert(key, force);
        }
    }
}

fn find_references(
    module_name: &ModuleName,
    name_to_idx: &BTreeMap<SmolStr, usize>,
    expr: &Expr,
) -> RefMap {
    let mut refs = RefMap::new();
    visit_delay_force_ref(expr, 0, Some(0), &mut |delay, force, q| {
        let matches = match &q.qualifier {
            QualifiedBy::SourcePos(_) => true,
            QualifiedBy::ModuleName(mn) => mn == module_name,
        };
        if matches && let Some(&idx) = name_to_idx.get(&q.identifier) {
            merge_force_entry(refs.entry(delay).or_default(), idx, force);
        }
    });
    refs
}

fn visit_delay_force_ref<F>(expr: &Expr, delay: usize, force: Option<usize>, f: &mut F)
where
    F: FnMut(usize, Option<usize>, &Qualified),
{
    match expr {
        Expr::Var { value, .. } => f(delay, force, value),
        Expr::Abs { body, .. } => {
            if force == Some(0) {
                visit_delay_force_ref(body, delay + 1, force, f);
            } else {
                visit_delay_force_ref(body, delay, force.map(|n| n - 1), f);
            }
        }
        Expr::App { abstraction, argument, .. } => {
            if is_unsafe_partial(abstraction)
                && let Expr::Abs { body, .. } = argument.as_ref()
            {
                visit_delay_force_ref(body, delay, force, f);
                return;
            }
            let mut val_args = vec![argument.as_ref()];
            let mut cur = abstraction.as_ref();
            loop {
                match cur {
                    Expr::App { abstraction: inner_fn, argument: inner_arg, .. } => {
                        val_args.push(inner_arg.as_ref());
                        cur = inner_fn.as_ref();
                    }
                    Expr::TypeApp { expression, .. } => {
                        cur = expression.as_ref();
                    }
                    _ => break,
                }
            }
            val_args.reverse();
            let is_ctor = matches!(
                cur,
                Expr::Var { ann, .. }
                    if matches!(ann.meta, Some(Meta::IsConstructor { .. } | Meta::IsNewtype))
            );
            if is_ctor {
                if let Expr::Var { value, .. } = cur {
                    f(delay, force, value);
                }
                for arg in val_args {
                    visit_delay_force_ref(arg, delay, force, f);
                }
            } else {
                let len = val_args.len();
                visit_delay_force_ref(cur, delay, force.map(|n| n + len), f);
                for arg in val_args {
                    visit_delay_force_ref(arg, delay, None, f);
                }
            }
        }
        Expr::Case { expressions, alternatives, .. } => {
            for e in expressions {
                visit_delay_force_ref(e, delay, None, f);
            }
            for alt in alternatives {
                match &alt.result {
                    CaseResult::Unguarded(e) => visit_delay_force_ref(e, delay, force, f),
                    CaseResult::Guarded(guards) => {
                        for g in guards {
                            visit_delay_force_ref(&g.guard, delay, force, f);
                            visit_delay_force_ref(&g.expression, delay, force, f);
                        }
                    }
                }
            }
        }
        Expr::Let { binds, expression, .. } => {
            for bind in binds {
                match bind {
                    Bind::NonRec(b) => visit_delay_force_ref(&b.expression, delay, None, f),
                    Bind::Rec(bs) => {
                        for b in bs {
                            visit_delay_force_ref(&b.expression, delay, None, f);
                        }
                    }
                }
            }
            visit_delay_force_ref(expression, delay, force, f);
        }
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => {
                for item in items {
                    visit_delay_force_ref(item, delay, force, f);
                }
            }
            Literal::Object(fields) => {
                for (_, val) in fields {
                    visit_delay_force_ref(val, delay, force, f);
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
            visit_delay_force_ref(expression, delay, force, f);
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            visit_delay_force_ref(expression, delay, force, f);
            for (_, val) in updates {
                visit_delay_force_ref(val, delay, force, f);
            }
        }
    }
}

fn rewrite_force_calls(
    module_name: &ModuleName,
    rep_map: &BTreeMap<SmolStr, Option<usize>>,
    expr: Expr,
) -> Expr {
    rewrite_delay_force(expr, 0, Some(0), &|delay, _force, ann, q| {
        let matches = match &q.qualifier {
            QualifiedBy::SourcePos(_) => true,
            QualifiedBy::ModuleName(mn) => mn == module_name,
        };
        if matches
            && let Some(max_force_opt) = rep_map.get(&q.identifier)
            && match max_force_opt {
                None => true,
                Some(max_force) => *max_force >= delay,
            }
        {
            return make_force_call(&ann, &q.identifier);
        }
        Expr::Var { ann, value: q }
    })
}

fn rewrite_delay_force<F>(expr: Expr, delay: usize, force: Option<usize>, f: &F) -> Expr
where
    F: Fn(usize, Option<usize>, Ann, Qualified) -> Expr,
{
    match expr {
        Expr::Var { ann, value } => f(delay, force, ann, value),
        Expr::Abs { ann, argument, body } => {
            let next_body = if force == Some(0) {
                rewrite_delay_force(*body, delay + 1, force, f)
            } else {
                rewrite_delay_force(*body, delay, force.map(|n| n - 1), f)
            };
            Expr::Abs { ann, argument, body: Box::new(next_body) }
        }
        Expr::App { ann, abstraction, argument } => {
            if is_unsafe_partial(&abstraction)
                && let Expr::Abs { ann: abs_ann, argument: abs_arg, body } = *argument
            {
                let next_body = rewrite_delay_force(*body, delay, force, f);
                return Expr::App {
                    ann,
                    abstraction,
                    argument: Box::new(Expr::Abs {
                        ann: abs_ann,
                        argument: abs_arg,
                        body: Box::new(next_body),
                    }),
                };
            }
            let mut spine = vec![SpineItem::ValArg(ann, *argument)];
            let mut val_count = 1usize;
            let mut cur = *abstraction;
            loop {
                match cur {
                    Expr::App { ann: a, abstraction: inner_fn, argument: inner_arg } => {
                        spine.push(SpineItem::ValArg(a, *inner_arg));
                        val_count += 1;
                        cur = *inner_fn;
                    }
                    Expr::TypeApp { ann: a, expression, type_argument } => {
                        spine.push(SpineItem::TypeArg(a, type_argument));
                        cur = *expression;
                    }
                    other => {
                        cur = other;
                        break;
                    }
                }
            }
            spine.reverse();
            let is_ctor = matches!(
                &cur,
                Expr::Var { ann, .. }
                    if matches!(ann.meta, Some(Meta::IsConstructor { .. } | Meta::IsNewtype))
            );
            let mut rebuilt = if is_ctor {
                match cur {
                    Expr::Var { ann, value } => f(delay, force, ann, value),
                    other => other,
                }
            } else {
                rewrite_delay_force(cur, delay, force.map(|n| n + val_count), f)
            };
            let arg_force = if is_ctor { force } else { None };
            for item in spine {
                rebuilt = match item {
                    SpineItem::TypeArg(a, ty) => Expr::TypeApp {
                        ann: a,
                        expression: Box::new(rebuilt),
                        type_argument: ty,
                    },
                    SpineItem::ValArg(a, arg_expr) => Expr::App {
                        ann: a,
                        abstraction: Box::new(rebuilt),
                        argument: Box::new(rewrite_delay_force(arg_expr, delay, arg_force, f)),
                    },
                };
            }
            rebuilt
        }
        Expr::Case { ann, expressions, alternatives } => Expr::Case {
            ann,
            expressions: expressions
                .into_iter()
                .map(|e| rewrite_delay_force(e, delay, None, f))
                .collect(),
            alternatives: alternatives
                .into_iter()
                .map(|alt| CaseAlternative {
                    binders: alt.binders,
                    result: match alt.result {
                        CaseResult::Unguarded(e) => {
                            CaseResult::Unguarded(rewrite_delay_force(e, delay, force, f))
                        }
                        CaseResult::Guarded(guards) => CaseResult::Guarded(
                            guards
                                .into_iter()
                                .map(|GuardedExpr { guard, expression }| GuardedExpr {
                                    guard: rewrite_delay_force(guard, delay, force, f),
                                    expression: rewrite_delay_force(expression, delay, force, f),
                                })
                                .collect(),
                        ),
                    },
                })
                .collect(),
        },
        Expr::Let { ann, binds, expression } => Expr::Let {
            ann,
            binds: binds
                .into_iter()
                .map(|bind| match bind {
                    Bind::NonRec(mut b) => {
                        b.expression = rewrite_delay_force(b.expression, delay, None, f);
                        Bind::NonRec(b)
                    }
                    Bind::Rec(bs) => Bind::Rec(
                        bs.into_iter()
                            .map(|mut b| {
                                b.expression = rewrite_delay_force(b.expression, delay, None, f);
                                b
                            })
                            .collect(),
                    ),
                })
                .collect(),
            expression: Box::new(rewrite_delay_force(*expression, delay, force, f)),
        },
        Expr::Literal { ann, value } => Expr::Literal {
            ann,
            value: match value {
                Literal::Array(items) => Literal::Array(
                    items
                        .into_iter()
                        .map(|e| rewrite_delay_force(e, delay, force, f))
                        .collect(),
                ),
                Literal::Object(fields) => Literal::Object(
                    fields
                        .into_iter()
                        .map(|(k, v)| (k, rewrite_delay_force(v, delay, force, f)))
                        .collect(),
                ),
                other => other,
            },
        },
        Expr::Constructor { .. } => expr,
        Expr::Accessor { ann, field_name, expression } => Expr::Accessor {
            ann,
            field_name,
            expression: Box::new(rewrite_delay_force(*expression, delay, force, f)),
        },
        Expr::ObjectUpdate { ann, expression, copy, updates } => Expr::ObjectUpdate {
            ann,
            expression: Box::new(rewrite_delay_force(*expression, delay, force, f)),
            copy,
            updates: updates
                .into_iter()
                .map(|(k, v)| (k, rewrite_delay_force(v, delay, force, f)))
                .collect(),
        },
        Expr::TypeApp { ann, expression, type_argument } => Expr::TypeApp {
            ann,
            expression: Box::new(rewrite_delay_force(*expression, delay, force, f)),
            type_argument,
        },
    }
}

fn is_unsafe_partial(expr: &Expr) -> bool {
    match expr {
        Expr::TypeApp { expression, .. } => is_unsafe_partial(expression),
        Expr::Var { value, .. } => match &value.qualifier {
            QualifiedBy::ModuleName(mn) => {
                mn.segments().len() == 2
                    && mn.segments()[0] == "Partial"
                    && mn.segments()[1] == "Unsafe"
                    && value.identifier == "unsafePartial"
            }
            QualifiedBy::SourcePos(_) => false,
        },
        _ => false,
    }
}

fn search_reachable(
    count: usize,
    start: usize,
    refs_by_idx: &[RefMap],
) -> Option<BTreeMap<usize, usize>> {
    let mut best: Vec<Option<usize>> = vec![None; count];
    let mut frontier: Vec<(usize, usize)> = vec![(start, 0)];

    for round in 0..=count {
        if frontier.is_empty() {
            break;
        }
        let mut next_frontier: BTreeMap<usize, usize> = BTreeMap::new();
        for (u, force) in frontier {
            for (&delay, targets) in &refs_by_idx[u] {
                if delay > force {
                    break;
                }
                for (&v, &target_force_opt) in targets {
                    let target_force = target_force_opt?;
                    let next_force = force - delay + target_force;
                    if v == start {
                        if next_force > 0 {
                            return None;
                        }
                        best[start] = Some(0);
                    } else if best[v].is_none_or(|old| next_force > old) {
                        if round == count {
                            return None;
                        }
                        best[v] = Some(next_force);
                        next_frontier
                            .entry(v)
                            .and_modify(|e| *e = (*e).max(next_force))
                            .or_insert(next_force);
                    }
                }
            }
        }
        frontier = next_frontier.into_iter().collect();
    }

    let mut result = BTreeMap::new();
    for (idx, val) in best.into_iter().enumerate() {
        if let Some(f) = val {
            result.insert(idx, f);
        }
    }
    Some(result)
}

fn lazify_ident(ident: &SmolStr) -> SmolStr {
    format_smolstr!("$lazy_{ident}")
}

fn make_force_call(ann: &Ann, ident: &SmolStr) -> Expr {
    let null_ann = Ann::span(SourceSpan::empty());
    Expr::App {
        ann: null_ann.clone(),
        abstraction: Box::new(Expr::Var {
            ann: null_ann.clone(),
            value: Qualified::local(lazify_ident(ident)),
        }),
        argument: Box::new(Expr::Literal {
            ann: null_ann,
            value: Literal::Int(i64::from(ann.source_span.start.line)),
        }),
    }
}

fn from_rgi(module_name: &ModuleName, ident: SmolStr, item: RecursiveGroupItem) -> Binding {
    let null_ann = Ann::span(SourceSpan::empty());
    match item {
        RecursiveGroupItem::EagerBinding(ann, expr) => {
            Binding { ann, identifier: ident, expression: expr }
        }
        RecursiveGroupItem::LazyDefinition(expr) => {
            let run_fn3 = Expr::Var {
                ann: null_ann.clone(),
                value: Qualified::by_module(
                    ModuleName::parse("Data.Function.Uncurried"),
                    SmolStr::new("runFn3"),
                ),
            };
            let runtime_lazy = Expr::Var {
                ann: null_ann.clone(),
                value: Qualified::local(SmolStr::new("$runtime_lazy")),
            };
            let name_lit = Expr::Literal {
                ann: null_ann.clone(),
                value: Literal::String(PsString::from_utf8(ident.as_str())),
            };
            let mod_lit = Expr::Literal {
                ann: null_ann.clone(),
                value: Literal::String(PsString::from_utf8(&module_name.dotted())),
            };
            let thunk = Expr::Abs {
                ann: null_ann.clone(),
                argument: SmolStr::new("$__unused"),
                body: Box::new(expr),
            };
            let mut app = Expr::App {
                ann: null_ann.clone(),
                abstraction: Box::new(run_fn3),
                argument: Box::new(runtime_lazy),
            };
            for arg in [name_lit, mod_lit, thunk] {
                app = Expr::App {
                    ann: null_ann.clone(),
                    abstraction: Box::new(app),
                    argument: Box::new(arg),
                };
            }
            Binding { ann: null_ann, identifier: lazify_ident(&ident), expression: app }
        }
        RecursiveGroupItem::LazyBinding(ann) => {
            let call = make_force_call(&ann, &ident);
            Binding { ann, identifier: ident, expression: call }
        }
    }
}

struct LazinessTarjan<'a> {
    edges: &'a [Vec<usize>],
    next_index: usize,
    indices: Vec<Option<usize>>,
    lowlinks: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
}

impl<'a> LazinessTarjan<'a> {
    fn strongconnect(&mut self, v: usize) {
        let idx = self.next_index;
        self.next_index += 1;
        self.indices[v] = Some(idx);
        self.lowlinks[v] = idx;
        self.stack.push(v);
        self.on_stack[v] = true;

        for &w in &self.edges[v] {
            if self.indices[w].is_none() {
                self.strongconnect(w);
                if self.lowlinks[w] < self.lowlinks[v] {
                    self.lowlinks[v] = self.lowlinks[w];
                }
            } else if self.on_stack[w] {
                let w_idx = self.indices[w].unwrap();
                if w_idx < self.lowlinks[v] {
                    self.lowlinks[v] = w_idx;
                }
            }
        }

        if self.lowlinks[v] == idx {
            let mut component = Vec::new();
            while let Some(w) = self.stack.pop() {
                self.on_stack[w] = false;
                component.push(w);
                if w == v {
                    break;
                }
            }
            self.sccs.push(component);
        }
    }
}

fn tarjan_scc_laziness(count: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut state = LazinessTarjan {
        edges,
        next_index: 0,
        indices: vec![None; count],
        lowlinks: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..count {
        if state.indices[v].is_none() {
            state.strongconnect(v);
        }
    }
    state.sccs
}
