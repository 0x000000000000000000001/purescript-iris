use std::collections::BTreeMap;

use num_bigint::BigInt;
use smol_str::SmolStr;
use tcorefn::ast::{
    Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, Expr, GuardedExpr, Literal, Module,
    SourceSpan,
};
use tcorefn::meta::{ConstructorType, Meta};
use tcorefn::passes::cse::optimize_common_subexpressions;
use tcorefn::passes::laziness::apply_laziness_transform;
use tcorefn::passes::optimize_and_annotate_module;
use tcorefn::passes::optimizer::optimize_data_function_apply;
use tcorefn::passes::regroup::regroup_top_decls;
use tcorefn::passes::renamer::rename_in_module;
use tcorefn::passes::usage::annotate_usage;
use tcorefn::ps_string::PsString;
use tcorefn::types::{CoreFnType, ModuleName, Qualified, SourcePos};
use tcorefn::usage::{BindingId, BindingUsage, LastLocalUse, UsageInfo, VariableUse};

fn empty_module(decls: Vec<Bind>) -> Module {
    Module {
        source_span: SourceSpan::empty(),
        comments: Vec::new(),
        module_name: ModuleName::parse("Test.CoreFn"),
        module_path: "src/Test/CoreFn.purs".to_owned(),
        imports: Vec::new(),
        exports: Vec::new(),
        re_exports: BTreeMap::new(),
        foreign: Vec::new(),
        decls,
        data_decls: Vec::new(),
        class_decls: Vec::new(),
    }
}

fn local_var(name: &str) -> Expr {
    Expr::Var { ann: Ann::empty(), value: Qualified::local(SmolStr::new(name)) }
}

fn global_var(module: &str, name: &str) -> Expr {
    Expr::Var {
        ann: Ann::empty(),
        value: Qualified::by_module(ModuleName::parse(module), SmolStr::new(name)),
    }
}

fn unit_lit() -> Expr {
    Expr::Literal { ann: Ann::empty(), value: Literal::Boolean(true) }
}

fn arr_lit(items: Vec<Expr>) -> Expr {
    Expr::Literal { ann: Ann::empty(), value: Literal::Array(items) }
}

fn app(f: Expr, x: Expr) -> Expr {
    Expr::App { ann: Ann::empty(), abstraction: Box::new(f), argument: Box::new(x) }
}

fn abs(arg: &str, body: Expr) -> Expr {
    Expr::Abs { ann: Ann::empty(), argument: SmolStr::new(arg), body: Box::new(body) }
}

fn annotate_expr(expr: Expr) -> Expr {
    let m = empty_module(vec![Bind::NonRec(Binding {
        ann: Ann::empty(),
        identifier: SmolStr::new("test"),
        expression: expr,
    })]);
    let annotated = annotate_usage(m);
    let Bind::NonRec(b) = &annotated.decls[0] else {
        panic!("expected NonRec");
    };
    b.expression.clone()
}

fn b_id(ann: &Ann) -> Option<BindingId> {
    ann.usage.as_ref()?.binding_usage.as_ref().map(|b| b.binding_id)
}

fn b_count(ann: &Ann) -> Option<Option<BigInt>> {
    Some(ann.usage.as_ref()?.binding_usage.as_ref()?.max_uses.clone())
}

fn b_escaping(ann: &Ann) -> Option<Option<bool>> {
    Some(ann.usage.as_ref()?.binding_usage.as_ref()?.has_escaping_use_context)
}

fn v_id(ann: &Ann) -> Option<BindingId> {
    ann.usage.as_ref()?.variable_use.map(|v| v.binding_id)
}

fn v_last(ann: &Ann) -> Option<LastLocalUse> {
    ann.usage.as_ref()?.variable_use.map(|v| v.last_local_use)
}

#[test]
fn optimizer_eliminates_apply_and_apply_flipped_through_type_apps() {
    let apply_fn = Expr::TypeApp {
        ann: Ann::with_type(SourceSpan::empty(), Some(CoreFnType::Int)),
        expression: Box::new(Expr::TypeApp {
            ann: Ann::empty(),
            expression: Box::new(global_var("Data.Function", "apply")),
            type_argument: CoreFnType::Int,
        }),
        type_argument: CoreFnType::String,
    };
    let flipped_fn = Expr::TypeApp {
        ann: Ann::empty(),
        expression: Box::new(global_var("Data.Function", "applyFlipped")),
        type_argument: CoreFnType::Int,
    };
    let f = Expr::TypeApp {
        ann: Ann::empty(),
        expression: Box::new(global_var("Test.CoreFn", "f")),
        type_argument: CoreFnType::Int,
    };
    let x = Expr::Literal {
        ann: Ann::with_type(SourceSpan::empty(), Some(CoreFnType::Int)),
        value: Literal::Int(42),
    };
    let result_ann = Ann::with_type(SourceSpan::empty(), Some(CoreFnType::String));

    let apply_call = Expr::App {
        ann: result_ann.clone(),
        abstraction: Box::new(app(apply_fn, f.clone())),
        argument: Box::new(x.clone()),
    };
    let flipped_call = Expr::App {
        ann: result_ann.clone(),
        abstraction: Box::new(app(flipped_fn, x.clone())),
        argument: Box::new(f.clone()),
    };

    let m = empty_module(vec![
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("a"),
            expression: apply_call,
        }),
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("b"),
            expression: flipped_call,
        }),
    ]);

    let opt = optimize_data_function_apply(m);
    let expected = Expr::App {
        ann: result_ann,
        abstraction: Box::new(f),
        argument: Box::new(x),
    };

    let Bind::NonRec(ba) = &opt.decls[0] else { panic!() };
    let Bind::NonRec(bb) = &opt.decls[1] else { panic!() };
    assert_eq!(ba.expression, expected);
    assert_eq!(bb.expression, expected);
}

#[test]
fn usage_unused_and_single_use_parameter() {
    let unused_let = annotate_expr(Expr::Let {
        ann: Ann::empty(),
        binds: vec![Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("x"),
            expression: unit_lit(),
        })],
        expression: Box::new(unit_lit()),
    });
    let Expr::Let { binds, .. } = unused_let else { panic!() };
    let Bind::NonRec(b) = &binds[0] else { panic!() };
    assert_eq!(b_count(&b.ann), Some(Some(BigInt::from(0))));
    assert_eq!(b_escaping(&b.ann), Some(Some(false)));

    let once_abs = annotate_expr(abs("y", local_var("y")));
    let Expr::Abs { ann, body, .. } = once_abs else { panic!() };
    let Expr::Var { ann: use_ann, .. } = *body else { panic!() };
    assert_eq!(b_count(&ann), Some(Some(BigInt::from(1))));
    assert_eq!(v_id(&use_ann), b_id(&ann));
    assert_eq!(v_last(&use_ann), Some(LastLocalUse::ProvenLastLocalUse));
}

#[test]
fn usage_counts_per_parameter_instance_even_when_function_called_twice() {
    let expr = Expr::Let {
        ann: Ann::empty(),
        binds: vec![Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("f"),
            expression: abs("x", arr_lit(vec![local_var("x"), local_var("x")])),
        })],
        expression: Box::new(arr_lit(vec![
            app(local_var("f"), unit_lit()),
            app(local_var("f"), unit_lit()),
        ])),
    };
    let Expr::Let { binds, .. } = annotate_expr(expr) else { panic!() };
    let Bind::NonRec(fb) = &binds[0] else { panic!() };
    let Expr::Abs { ann: x_ann, body, .. } = &fb.expression else { panic!() };
    let Expr::Literal { value: Literal::Array(items), .. } = body.as_ref() else { panic!() };
    assert_eq!(b_count(&fb.ann), Some(Some(BigInt::from(2))));
    assert_eq!(b_count(x_ann), Some(Some(BigInt::from(2))));
    assert_eq!(v_id(items[0].annotation()), b_id(x_ann));
    assert_eq!(v_id(items[1].annotation()), b_id(x_ann));
    assert_eq!(v_last(items[0].annotation()), Some(LastLocalUse::UnknownLastLocalUse));
    assert_eq!(v_last(items[1].annotation()), Some(LastLocalUse::ProvenLastLocalUse));
}

#[test]
fn usage_exclusive_branches_max_and_guards_liveness() {
    let exclusive = annotate_expr(abs(
        "x",
        Expr::Case {
            ann: Ann::empty(),
            expressions: vec![unit_lit()],
            alternatives: vec![
                CaseAlternative {
                    binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                    result: CaseResult::Unguarded(arr_lit(vec![local_var("x"), local_var("x")])),
                },
                CaseAlternative {
                    binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                    result: CaseResult::Unguarded(local_var("x")),
                },
            ],
        },
    ));
    let Expr::Abs { ann: x_ann, body, .. } = exclusive else { panic!() };
    let Expr::Case { alternatives, .. } = *body else { panic!() };
    assert_eq!(b_count(&x_ann), Some(Some(BigInt::from(2))));
    let CaseResult::Unguarded(Expr::Literal { value: Literal::Array(b0), .. }) =
        &alternatives[0].result
    else {
        panic!()
    };
    let CaseResult::Unguarded(b1) = &alternatives[1].result else { panic!() };
    assert_eq!(v_last(b0[0].annotation()), Some(LastLocalUse::UnknownLastLocalUse));
    assert_eq!(v_last(b0[1].annotation()), Some(LastLocalUse::ProvenLastLocalUse));
    assert_eq!(v_last(b1.annotation()), Some(LastLocalUse::ProvenLastLocalUse));

    let guarded = annotate_expr(abs(
        "x",
        Expr::Case {
            ann: Ann::empty(),
            expressions: vec![unit_lit()],
            alternatives: vec![
                CaseAlternative {
                    binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                    result: CaseResult::Guarded(vec![GuardedExpr {
                        guard: local_var("x"),
                        expression: unit_lit(),
                    }]),
                },
                CaseAlternative {
                    binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                    result: CaseResult::Unguarded(local_var("x")),
                },
            ],
        },
    ));
    let Expr::Abs { ann: gx_ann, body: gbody, .. } = guarded else { panic!() };
    let Expr::Case { alternatives: galts, .. } = *gbody else { panic!() };
    assert_eq!(b_count(&gx_ann), Some(Some(BigInt::from(2))));
    let CaseResult::Guarded(gs) = &galts[0].result else { panic!() };
    let CaseResult::Unguarded(fb) = &galts[1].result else { panic!() };
    assert_eq!(v_last(gs[0].guard.annotation()), Some(LastLocalUse::UnknownLastLocalUse));
    assert_eq!(v_last(fb.annotation()), Some(LastLocalUse::ProvenLastLocalUse));
}

#[test]
fn usage_post_case_use_and_closure_capture_and_escaping() {
    let branch = Expr::Case {
        ann: Ann::empty(),
        expressions: vec![unit_lit()],
        alternatives: vec![
            CaseAlternative {
                binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                result: CaseResult::Unguarded(local_var("x")),
            },
            CaseAlternative {
                binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                result: CaseResult::Unguarded(local_var("x")),
            },
        ],
    };
    let post = annotate_expr(abs("x", arr_lit(vec![branch, local_var("x")])));
    let Expr::Abs { ann: x_ann, body, .. } = post else { panic!() };
    let Expr::Literal { value: Literal::Array(items), .. } = *body else { panic!() };
    let Expr::Case { alternatives, .. } = &items[0] else { panic!() };
    assert_eq!(b_count(&x_ann), Some(Some(BigInt::from(2))));
    let CaseResult::Unguarded(l) = &alternatives[0].result else { panic!() };
    let CaseResult::Unguarded(r) = &alternatives[1].result else { panic!() };
    assert_eq!(v_last(l.annotation()), Some(LastLocalUse::UnknownLastLocalUse));
    assert_eq!(v_last(r.annotation()), Some(LastLocalUse::UnknownLastLocalUse));
    assert_eq!(v_last(items[1].annotation()), Some(LastLocalUse::ProvenLastLocalUse));

    let cap = annotate_expr(abs("x", arr_lit(vec![abs("y", local_var("x")), local_var("x")])));
    let Expr::Abs { ann: cx_ann, body: cbody, .. } = cap else { panic!() };
    let Expr::Literal { value: Literal::Array(citems), .. } = *cbody else { panic!() };
    let Expr::Abs { ann: y_ann, body: inner, .. } = &citems[0] else { panic!() };
    assert_eq!(b_count(&cx_ann), Some(None));
    assert_eq!(b_count(y_ann), Some(Some(BigInt::from(0))));
    assert_eq!(v_last(inner.annotation()), Some(LastLocalUse::UnknownLastLocalUse));
    assert_eq!(v_last(citems[1].annotation()), Some(LastLocalUse::UnknownLastLocalUse));

    let scrut_closure = annotate_expr(abs(
        "x",
        Expr::Case {
            ann: Ann::empty(),
            expressions: vec![abs("y", app(global_var("Test.CoreFn", "f"), local_var("x")))],
            alternatives: vec![CaseAlternative {
                binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                result: CaseResult::Unguarded(unit_lit()),
            }],
        },
    ));
    let Expr::Abs { ann: sx_ann, .. } = scrut_closure else { panic!() };
    assert_eq!(b_count(&sx_ann), Some(None));
    assert_eq!(b_escaping(&sx_ann), Some(Some(true)));
}

#[test]
fn usage_non_escaping_scrutinee_and_let_propagation_and_recursion_and_shadowing() {
    let non_esc = annotate_expr(abs(
        "x",
        Expr::Case {
            ann: Ann::empty(),
            expressions: vec![local_var("x")],
            alternatives: vec![CaseAlternative {
                binders: vec![Binder::NullBinder { ann: Ann::empty() }],
                result: CaseResult::Unguarded(unit_lit()),
            }],
        },
    ));
    let Expr::Abs { ann: nx_ann, .. } = non_esc else { panic!() };
    assert_eq!(b_count(&nx_ann), Some(Some(BigInt::from(1))));
    assert_eq!(b_escaping(&nx_ann), Some(Some(false)));

    let rec_let = annotate_expr(Expr::Let {
        ann: Ann::empty(),
        binds: vec![Bind::Rec(vec![Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("loop"),
            expression: abs("n", app(local_var("loop"), local_var("n"))),
        }])],
        expression: Box::new(app(local_var("loop"), unit_lit())),
    });
    let Expr::Let { binds, expression, .. } = rec_let else { panic!() };
    let Bind::Rec(rbs) = &binds[0] else { panic!() };
    assert_eq!(b_count(&rbs[0].ann), Some(None));
    let Expr::App { abstraction, .. } = *expression else { panic!() };
    assert_eq!(v_last(abstraction.annotation()), Some(LastLocalUse::UnknownLastLocalUse));

    let shadow = annotate_expr(abs(
        "x",
        Expr::Let {
            ann: Ann::empty(),
            binds: vec![Bind::NonRec(Binding {
                ann: Ann::empty(),
                identifier: SmolStr::new("x"),
                expression: local_var("x"),
            })],
            expression: Box::new(local_var("x")),
        },
    ));
    let Expr::Abs { ann: outer_x, body, .. } = shadow else { panic!() };
    let Expr::Let { binds: sbinds, expression: sbody, .. } = *body else { panic!() };
    let Bind::NonRec(inner_x) = &sbinds[0] else { panic!() };
    assert_ne!(b_id(&outer_x), b_id(&inner_x.ann));
    assert_eq!(v_id(inner_x.expression.annotation()), b_id(&outer_x));
    assert_eq!(v_id(sbody.annotation()), b_id(&inner_x.ann));
}

#[test]
fn usage_globals_unannotated_and_idempotent_clearing_stale_usage() {
    let stale_ann = Ann {
        source_span: SourceSpan::empty(),
        comments: Vec::new(),
        expr_type: None,
        meta: None,
        usage: Some(UsageInfo {
            binding_usage: Some(BindingUsage {
                binding_id: BindingId(999),
                max_uses: Some(BigInt::from(42)),
                has_escaping_use_context: Some(true),
            }),
            variable_use: Some(VariableUse {
                binding_id: BindingId(888),
                last_local_use: LastLocalUse::ProvenLastLocalUse,
            }),
        }),
    };
    let m = empty_module(vec![Bind::NonRec(Binding {
        ann: stale_ann.clone(),
        identifier: SmolStr::new("top"),
        expression: abs(
            "x",
            arr_lit(vec![
                Expr::Var {
                    ann: stale_ann,
                    value: Qualified::by_module(ModuleName::parse("Test.CoreFn"), SmolStr::new("top")),
                },
                local_var("x"),
            ]),
        ),
    })]);
    let once = annotate_usage(m);
    let twice = annotate_usage(once.clone());
    assert_eq!(once, twice);

    let Bind::NonRec(top) = &once.decls[0] else { panic!() };
    assert_eq!(top.ann.usage, None);
    let Expr::Abs { body, .. } = &top.expression else { panic!() };
    let Expr::Literal { value: Literal::Array(items), .. } = body.as_ref() else { panic!() };
    assert_eq!(items[0].annotation().usage, None);
}

#[test]
fn cse_floats_typed_distinct_synthetic_apps_and_renames_cleanly() {
    let synth_int = Expr::App {
        ann: Ann {
            source_span: SourceSpan::empty(),
            comments: Vec::new(),
            expr_type: Some(CoreFnType::Int),
            meta: Some(Meta::IsSyntheticApp),
            usage: None,
        },
        abstraction: Box::new(Expr::TypeApp {
            ann: Ann::empty(),
            expression: Box::new(global_var("Data.Semiring", "add")),
            type_argument: CoreFnType::Int,
        }),
        argument: Box::new(global_var("Data.Semiring", "semiringInt")),
    };
    let synth_num = Expr::App {
        ann: Ann {
            source_span: SourceSpan::empty(),
            comments: Vec::new(),
            expr_type: Some(CoreFnType::Number),
            meta: Some(Meta::IsSyntheticApp),
            usage: None,
        },
        abstraction: Box::new(Expr::TypeApp {
            ann: Ann::empty(),
            expression: Box::new(global_var("Data.Semiring", "add")),
            type_argument: CoreFnType::Int,
        }),
        argument: Box::new(global_var("Data.Semiring", "semiringInt")),
    };

    let m = empty_module(vec![
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("add"),
            expression: unit_lit(),
        }),
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("useBoth"),
            expression: arr_lit(vec![
                synth_int.clone(),
                synth_int,
                synth_num.clone(),
                synth_num,
            ]),
        }),
    ]);

    let result = rename_in_module(optimize_common_subexpressions(m));
    let names: Vec<&str> = result
        .decls
        .iter()
        .map(|b| match b {
            Bind::NonRec(x) => x.identifier.as_str(),
            Bind::Rec(_) => panic!("unexpected Rec"),
        })
        .collect();
    assert!(names.contains(&"add"));
    assert!(names.contains(&"add1"));
    assert!(names.contains(&"add2"));
    assert!(names.contains(&"useBoth"));
}

#[test]
fn regroup_top_decls_orders_dependencies_and_detects_cycles() {
    let mn = ModuleName::parse("Test.CoreFn");
    let m = empty_module(vec![
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("consumer"),
            expression: Expr::Var {
                ann: Ann::empty(),
                value: Qualified::by_module(mn.clone(), SmolStr::new("provider")),
            },
        }),
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("provider"),
            expression: unit_lit(),
        }),
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("selfRec"),
            expression: abs(
                "n",
                app(
                    Expr::Var {
                        ann: Ann::empty(),
                        value: Qualified::by_module(mn.clone(), SmolStr::new("selfRec")),
                    },
                    local_var("n"),
                ),
            ),
        }),
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("mutA"),
            expression: Expr::Var {
                ann: Ann::empty(),
                value: Qualified::by_module(mn.clone(), SmolStr::new("mutB")),
            },
        }),
        Bind::NonRec(Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("mutB"),
            expression: Expr::Var {
                ann: Ann::empty(),
                value: Qualified::by_module(mn, SmolStr::new("mutA")),
            },
        }),
    ]);

    let grouped = regroup_top_decls(m);
    let pos_provider = grouped
        .decls
        .iter()
        .position(|b| matches!(b, Bind::NonRec(x) if x.identifier == "provider"))
        .unwrap();
    let pos_consumer = grouped
        .decls
        .iter()
        .position(|b| matches!(b, Bind::NonRec(x) if x.identifier == "consumer"))
        .unwrap();
    assert!(pos_provider < pos_consumer);

    assert!(grouped
        .decls
        .iter()
        .any(|b| matches!(b, Bind::Rec(bs) if bs.len() == 1 && bs[0].identifier == "selfRec")));
    assert!(grouped
        .decls
        .iter()
        .any(|b| matches!(b, Bind::Rec(bs) if bs.len() == 2)));
}

#[test]
fn laziness_reorders_acyclic_and_lazifies_cyclic_groups() {
    let mn = ModuleName::parse("Test.CoreFn");
    let acyclic = vec![
        Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("x"),
            expression: abs(
                "a",
                Expr::Var {
                    ann: Ann::empty(),
                    value: Qualified::by_module(mn.clone(), SmolStr::new("y")),
                },
            ),
        },
        Binding {
            ann: Ann::empty(),
            identifier: SmolStr::new("y"),
            expression: unit_lit(),
        },
    ];
    let (res, had_lazy) = apply_laziness_transform(&mn, acyclic);
    assert!(!had_lazy);
    assert_eq!(res.len(), 2);

    let span = SourceSpan::new(SourcePos::new(10, 1), SourcePos::new(10, 10));
    let cyclic = vec![
        Binding {
            ann: Ann::span(span),
            identifier: SmolStr::new("x"),
            expression: abs(
                "a",
                Expr::Var {
                    ann: Ann::span(span),
                    value: Qualified::by_module(mn.clone(), SmolStr::new("y")),
                },
            ),
        },
        Binding {
            ann: Ann::span(span),
            identifier: SmolStr::new("y"),
            expression: app(
                Expr::Var {
                    ann: Ann::span(span),
                    value: Qualified::by_module(mn.clone(), SmolStr::new("x")),
                },
                unit_lit(),
            ),
        },
    ];
    let (res_cyc, had_lazy_cyc) = apply_laziness_transform(&mn, cyclic);
    assert!(had_lazy_cyc);
    assert!(res_cyc.iter().any(|b| b.identifier == "$lazy_y"));
    assert!(res_cyc.iter().any(|b| b.identifier == "y"));

    let ctor_var = Expr::Var {
        ann: Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: None,
            meta: Some(Meta::IsConstructor {
                constructor_type: ConstructorType::SumType,
                identifiers: vec![SmolStr::new("value0")],
            }),
            usage: None,
        },
        value: Qualified::by_module(ModuleName::parse("Data.Maybe"), SmolStr::new("Just")),
    };
    let ctor_typed = Expr::TypeApp {
        ann: Ann::span(span),
        expression: Box::new(ctor_var),
        type_argument: CoreFnType::Int,
    };
    let ctor_group = vec![
        Binding {
            ann: Ann::span(span),
            identifier: SmolStr::new("a"),
            expression: app(
                ctor_typed,
                Expr::Var {
                    ann: Ann::span(span),
                    value: Qualified::by_module(mn.clone(), SmolStr::new("b")),
                },
            ),
        },
        Binding {
            ann: Ann::span(span),
            identifier: SmolStr::new("b"),
            expression: abs(
                "u",
                Expr::Var {
                    ann: Ann::span(span),
                    value: Qualified::by_module(mn.clone(), SmolStr::new("a")),
                },
            ),
        },
    ];
    let (res_ctor, had_lazy_ctor) = apply_laziness_transform(&mn, ctor_group);
    assert!(!had_lazy_ctor);
    assert_eq!(res_ctor[0].identifier, "b");
    assert_eq!(res_ctor[1].identifier, "a");
}

#[test]
fn full_pipeline_is_symbol_cse_and_usage_consistent() {
    let is_sym = Expr::App {
        ann: Ann {
            source_span: SourceSpan::empty(),
            comments: Vec::new(),
            expr_type: Some(CoreFnType::Adt {
                fqn: Qualified::by_module(ModuleName::parse("Data.Symbol"), SmolStr::new("IsSymbol")),
                args: vec![CoreFnType::TypeLevelString(PsString::from("foo"))],
            }),
            meta: Some(Meta::IsSyntheticApp),
            usage: None,
        },
        abstraction: Box::new(Expr::Var {
            ann: Ann::empty(),
            value: Qualified::by_module(
                ModuleName::parse("Data.Symbol"),
                SmolStr::new("IsSymbol$Dict"),
            ),
        }),
        argument: Box::new(Expr::Literal {
            ann: Ann::empty(),
            value: Literal::Object(vec![(
                PsString::from("reflectSymbol"),
                abs(
                    "$__unused",
                    Expr::Literal {
                        ann: Ann::empty(),
                        value: Literal::String(PsString::from("foo")),
                    },
                ),
            )]),
        }),
    };

    let m = empty_module(vec![Bind::NonRec(Binding {
        ann: Ann::empty(),
        identifier: SmolStr::new("useSym"),
        expression: arr_lit(vec![is_sym.clone(), is_sym]),
    })]);
    let out = optimize_and_annotate_module(m);
    assert!(out
        .decls
        .iter()
        .any(|b| matches!(b, Bind::NonRec(x) if x.identifier == "fooIsSymbol")));
}

#[test]
fn move_quantifiers_to_front_hoists_and_avoids_capture() {
    use tcorefn::simplify_type::move_quantifiers_to_front;
    use tcorefn::types::ConstraintType;

    let bind_class = Qualified::by_module(ModuleName::parse("Control.Bind"), SmolStr::new("Bind"));
    let nested = CoreFnType::ForAll {
        vars: vec![SmolStr::new("m")],
        body: Box::new(CoreFnType::ConstrainedType {
            constraints: vec![ConstraintType {
                class_name: bind_class.clone(),
                args: vec![CoreFnType::TypeVar(SmolStr::new("m"))],
            }],
            body: Box::new(CoreFnType::ForAll {
                vars: vec![SmolStr::new("a"), SmolStr::new("m")],
                body: Box::new(CoreFnType::Func {
                    args: vec![CoreFnType::TypeVar(SmolStr::new("a"))],
                    ret: Box::new(CoreFnType::TypeVar(SmolStr::new("m"))),
                }),
            }),
        }),
    };
    let hoisted = move_quantifiers_to_front(nested);
    let CoreFnType::ForAll { vars, body } = hoisted else { panic!("expected ForAll") };
    assert_eq!(vars, vec![SmolStr::new("m"), SmolStr::new("a"), SmolStr::new("m1")]);
    let CoreFnType::ConstrainedType { constraints, body } = *body else {
        panic!("expected ConstrainedType");
    };
    assert_eq!(constraints[0].args, vec![CoreFnType::TypeVar(SmolStr::new("m"))]);
    assert_eq!(
        *body,
        CoreFnType::Func {
            args: vec![CoreFnType::TypeVar(SmolStr::new("a"))],
            ret: Box::new(CoreFnType::TypeVar(SmolStr::new("m1"))),
        }
    );
}

#[test]
fn normalize_type_app_spines_enables_monomorphic_cse_for_class_members() {
    use tcorefn::types::ConstraintType;

    let bind_class = Qualified::by_module(ModuleName::parse("Control.Bind"), SmolStr::new("Bind"));
    let eff = CoreFnType::Adt {
        fqn: Qualified::by_module(ModuleName::parse("Effect"), SmolStr::new("Effect")),
        args: Vec::new(),
    };
    let eff_of = |t: CoreFnType| CoreFnType::Adt {
        fqn: Qualified::by_module(ModuleName::parse("Effect"), SmolStr::new("Effect")),
        args: vec![t],
    };
    let bind_head_ty = CoreFnType::ForAll {
        vars: vec![SmolStr::new("m"), SmolStr::new("a"), SmolStr::new("b")],
        body: Box::new(CoreFnType::ConstrainedType {
            constraints: vec![ConstraintType {
                class_name: bind_class.clone(),
                args: vec![CoreFnType::TypeVar(SmolStr::new("m"))],
            }],
            body: Box::new(CoreFnType::Func {
                args: vec![CoreFnType::TypeApp {
                    constructor: Box::new(CoreFnType::TypeVar(SmolStr::new("m"))),
                    args: vec![CoreFnType::TypeVar(SmolStr::new("a"))],
                }],
                ret: Box::new(CoreFnType::TypeApp {
                    constructor: Box::new(CoreFnType::TypeVar(SmolStr::new("m"))),
                    args: vec![CoreFnType::TypeVar(SmolStr::new("b"))],
                }),
            }),
        }),
    };
    let after_m_ty = CoreFnType::ForAll {
        vars: vec![SmolStr::new("a"), SmolStr::new("b")],
        body: Box::new(CoreFnType::ConstrainedType {
            constraints: vec![ConstraintType { class_name: bind_class, args: vec![eff.clone()] }],
            body: Box::new(CoreFnType::Func {
                args: vec![eff_of(CoreFnType::TypeVar(SmolStr::new("a")))],
                ret: Box::new(eff_of(CoreFnType::TypeVar(SmolStr::new("b")))),
            }),
        }),
    };
    let after_dict_ty = CoreFnType::ForAll {
        vars: vec![SmolStr::new("a"), SmolStr::new("b")],
        body: Box::new(CoreFnType::Func {
            args: vec![eff_of(CoreFnType::TypeVar(SmolStr::new("a")))],
            ret: Box::new(eff_of(CoreFnType::TypeVar(SmolStr::new("b")))),
        }),
    };

    let make_call = |ret_ty: CoreFnType| {
        let var_bind = Expr::Var {
            ann: Ann::with_type(SourceSpan::empty(), Some(bind_head_ty.clone())),
            value: Qualified::by_module(ModuleName::parse("Control.Bind"), SmolStr::new("bind")),
        };
        let tapp_m = Expr::TypeApp {
            ann: Ann::with_type(SourceSpan::empty(), Some(after_m_ty.clone())),
            expression: Box::new(var_bind),
            type_argument: eff.clone(),
        };
        let app_dict = Expr::App {
            ann: Ann {
                source_span: SourceSpan::empty(),
                comments: Vec::new(),
                expr_type: Some(after_dict_ty.clone()),
                meta: Some(Meta::IsSyntheticApp),
                usage: None,
            },
            abstraction: Box::new(tapp_m),
            argument: Box::new(global_var("Effect", "bindEffect")),
        };
        let tapp_a = Expr::TypeApp {
            ann: Ann::with_type(
                SourceSpan::empty(),
                Some(CoreFnType::ForAll {
                    vars: vec![SmolStr::new("b")],
                    body: Box::new(CoreFnType::Func {
                        args: vec![eff_of(CoreFnType::Int)],
                        ret: Box::new(eff_of(CoreFnType::TypeVar(SmolStr::new("b")))),
                    }),
                }),
            ),
            expression: Box::new(app_dict),
            type_argument: CoreFnType::Int,
        };
        Expr::TypeApp {
            ann: Ann::with_type(
                SourceSpan::empty(),
                Some(CoreFnType::Func {
                    args: vec![eff_of(CoreFnType::Int)],
                    ret: Box::new(eff_of(ret_ty.clone())),
                }),
            ),
            expression: Box::new(tapp_a),
            type_argument: ret_ty,
        }
    };

    let m = empty_module(vec![Bind::NonRec(Binding {
        ann: Ann::empty(),
        identifier: SmolStr::new("run"),
        expression: arr_lit(vec![
            make_call(CoreFnType::Int),
            make_call(CoreFnType::Int),
            make_call(CoreFnType::String),
            make_call(CoreFnType::String),
        ]),
    })]);
    let out = optimize_and_annotate_module(m);
    let floated: Vec<&Binding> = out
        .decls
        .iter()
        .filter_map(|b| match b {
            Bind::NonRec(x) if x.identifier.starts_with("bind") => Some(x),
            _ => None,
        })
        .collect();
    assert_eq!(floated.len(), 2);
    for b in floated {
        assert!(!matches!(b.ann.expr_type, Some(CoreFnType::ForAll { .. })));
    }
}
