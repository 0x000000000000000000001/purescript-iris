use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::ast::{Bind, Binding, CaseResult, Expr, Literal, Module};
use crate::types::{ModuleName, QualifiedBy};

pub fn regroup_top_decls(mut module: Module) -> Module {
    let mut flat = Vec::new();
    for bind in module.decls {
        match bind {
            Bind::NonRec(binding) => flat.push(binding),
            Bind::Rec(bindings) => flat.extend(bindings),
        }
    }

    let count = flat.len();
    if count == 0 {
        module.decls = Vec::new();
        return module;
    }

    let mut index_by_name: FxHashMap<SmolStr, usize> = FxHashMap::default();
    for (idx, binding) in flat.iter().enumerate() {
        index_by_name.entry(SmolStr::clone(&binding.identifier)).or_insert(idx);
    }

    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(count);
    let mut self_loop = vec![false; count];

    for (idx, binding) in flat.iter().enumerate() {
        let mut refs = FxHashSet::default();
        collect_module_refs(&module.module_name, &binding.expression, &mut refs);
        let mut deps = Vec::new();
        for name in refs {
            if let Some(&target) = index_by_name.get(&name) {
                if target == idx {
                    self_loop[idx] = true;
                } else {
                    deps.push(target);
                }
            }
        }
        deps.sort_unstable();
        edges.push(deps);
    }

    let sccs = tarjan_scc(count, &edges);

    let mut slots: Vec<Option<Binding>> = flat.into_iter().map(Some).collect();
    let mut grouped = Vec::with_capacity(sccs.len());

    for mut scc in sccs {
        scc.sort_unstable();
        if scc.len() == 1 {
            let idx = scc[0];
            let binding = slots[idx].take().unwrap();
            if self_loop[idx] {
                grouped.push(Bind::Rec(vec![binding]));
            } else {
                grouped.push(Bind::NonRec(binding));
            }
        } else {
            let mut rec_binds = Vec::with_capacity(scc.len());
            for idx in scc {
                rec_binds.push(slots[idx].take().unwrap());
            }
            grouped.push(Bind::Rec(rec_binds));
        }
    }

    module.decls = grouped;
    module
}

fn collect_module_refs(module_name: &ModuleName, expr: &Expr, out: &mut FxHashSet<SmolStr>) {
    match expr {
        Expr::Literal { value, .. } => match value {
            Literal::Array(items) => {
                for item in items {
                    collect_module_refs(module_name, item, out);
                }
            }
            Literal::Object(fields) => {
                for (_, val) in fields {
                    collect_module_refs(module_name, val, out);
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
            collect_module_refs(module_name, expression, out);
        }
        Expr::ObjectUpdate { expression, updates, .. } => {
            collect_module_refs(module_name, expression, out);
            for (_, val) in updates {
                collect_module_refs(module_name, val, out);
            }
        }
        Expr::Abs { body, .. } => {
            collect_module_refs(module_name, body, out);
        }
        Expr::App { abstraction, argument, .. } => {
            collect_module_refs(module_name, abstraction, out);
            collect_module_refs(module_name, argument, out);
        }
        Expr::Var { value, .. } => {
            if let QualifiedBy::ModuleName(mn) = &value.qualifier
                && mn == module_name
            {
                out.insert(SmolStr::clone(&value.identifier));
            }
        }
        Expr::Case { expressions, alternatives, .. } => {
            for e in expressions {
                collect_module_refs(module_name, e, out);
            }
            for alt in alternatives {
                match &alt.result {
                    CaseResult::Unguarded(e) => collect_module_refs(module_name, e, out),
                    CaseResult::Guarded(guards) => {
                        for g in guards {
                            collect_module_refs(module_name, &g.guard, out);
                            collect_module_refs(module_name, &g.expression, out);
                        }
                    }
                }
            }
        }
        Expr::Let { binds, expression, .. } => {
            for bind in binds {
                match bind {
                    Bind::NonRec(b) => collect_module_refs(module_name, &b.expression, out),
                    Bind::Rec(bs) => {
                        for b in bs {
                            collect_module_refs(module_name, &b.expression, out);
                        }
                    }
                }
            }
            collect_module_refs(module_name, expression, out);
        }
    }
}

struct TarjanState<'a> {
    edges: &'a [Vec<usize>],
    next_index: usize,
    indices: Vec<Option<usize>>,
    lowlinks: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
}

impl<'a> TarjanState<'a> {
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

fn tarjan_scc(count: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut state = TarjanState {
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
