pub mod ast;
pub mod convert;
pub mod driver;
pub mod error;
pub mod meta;
pub mod passes;
pub mod ps_string;
pub mod simplify_type;
pub mod to_json;
pub mod types;
pub mod usage;

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use num_bigint::BigInt;
    use smol_str::SmolStr;

    use crate::ast::{
        Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, ClassDecl, ClassMethod, Comment,
        DataConstructor, DataDecl, Expr, ForeignImport, GuardedExpr, Literal, Module, ModuleImport,
        NumberLiteral, SourceSpan,
    };
    use crate::meta::{ConstructorType, Meta};
    use crate::ps_string::PsString;
    use crate::to_json::{module_to_json, module_to_json_string};
    use crate::types::{
        ConstraintType, CoreFnType, ModuleName, Qualified, RowFieldType, SourcePos,
    };
    use crate::usage::{BindingId, BindingUsage, LastLocalUse, UsageInfo, VariableUse};

    pub fn synthetic_full_module() -> Module {
        let span = SourceSpan::new(SourcePos::new(1, 1), SourcePos::new(42, 1));
        let mod_name = ModuleName::parse("Synthetic.Full");
        let prelude = ModuleName::parse("Prelude");
        let maybe_mod = ModuleName::parse("Data.Maybe");

        let lone_surrogate = PsString::from_code_units(vec![0x0061, 0xD800, 0x0062]);

        let row_closed = CoreFnType::Row {
            fields: vec![
                RowFieldType { label: PsString::from("x"), field_type: CoreFnType::Int },
                RowFieldType { label: lone_surrogate.clone(), field_type: CoreFnType::String },
            ],
            tail: None,
        };
        let row_open = CoreFnType::Row {
            fields: vec![RowFieldType {
                label: PsString::from("tag"),
                field_type: CoreFnType::TypeLevelString(lone_surrogate.clone()),
            }],
            tail: Some(Box::new(CoreFnType::TypeVar(SmolStr::new("r")))),
        };
        let hkt_type = CoreFnType::TypeApp {
            constructor: Box::new(CoreFnType::TypeVar(SmolStr::new("f"))),
            args: vec![CoreFnType::Int],
        };
        let adt_maybe_int = CoreFnType::Adt {
            fqn: Qualified::by_module(maybe_mod.clone(), SmolStr::new("Maybe")),
            args: vec![CoreFnType::Int],
        };
        let poly_constrained = CoreFnType::ForAll {
            vars: vec![SmolStr::new("f"), SmolStr::new("r")],
            body: Box::new(CoreFnType::ConstrainedType {
                constraints: vec![ConstraintType {
                    class_name: Qualified::by_module(prelude.clone(), SmolStr::new("Show")),
                    args: vec![hkt_type.clone()],
                }],
                body: Box::new(CoreFnType::Func {
                    args: vec![
                        CoreFnType::Record(Box::new(row_open)),
                        CoreFnType::Array(Box::new(CoreFnType::Number)),
                        CoreFnType::Boolean,
                        CoreFnType::Char,
                    ],
                    ret: Box::new(CoreFnType::Unit),
                }),
            }),
        };

        let mut re_exports = BTreeMap::new();
        re_exports.insert(prelude.clone(), vec![SmolStr::new("show"), SmolStr::new("unit")]);

        let abs_ann = Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: Some(CoreFnType::Func {
                args: vec![CoreFnType::Int],
                ret: Box::new(CoreFnType::Int),
            }),
            meta: None,
            usage: Some(UsageInfo {
                binding_usage: Some(BindingUsage {
                    binding_id: BindingId(0),
                    max_uses: Some(BigInt::from(2u32)),
                    has_escaping_use_context: Some(false),
                }),
                variable_use: None,
            }),
        };

        let let_y_ann = Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: Some(CoreFnType::Int),
            meta: None,
            usage: Some(UsageInfo {
                binding_usage: Some(BindingUsage {
                    binding_id: BindingId(1),
                    max_uses: Some(BigInt::from(1u32)),
                    has_escaping_use_context: Some(true),
                }),
                variable_use: None,
            }),
        };

        let var_x_first = Expr::Var {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type: Some(CoreFnType::Int),
                meta: None,
                usage: Some(UsageInfo {
                    binding_usage: None,
                    variable_use: Some(VariableUse {
                        binding_id: BindingId(0),
                        last_local_use: LastLocalUse::UnknownLastLocalUse,
                    }),
                }),
            },
            value: Qualified::local(SmolStr::new("x")),
        };

        let var_x_last = Expr::Var {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type: Some(CoreFnType::Int),
                meta: None,
                usage: Some(UsageInfo {
                    binding_usage: None,
                    variable_use: Some(VariableUse {
                        binding_id: BindingId(0),
                        last_local_use: LastLocalUse::ProvenLastLocalUse,
                    }),
                }),
            },
            value: Qualified::local(SmolStr::new("x")),
        };

        let var_y_last = Expr::Var {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type: Some(CoreFnType::Int),
                meta: None,
                usage: Some(UsageInfo {
                    binding_usage: None,
                    variable_use: Some(VariableUse {
                        binding_id: BindingId(1),
                        last_local_use: LastLocalUse::ProvenLastLocalUse,
                    }),
                }),
            },
            value: Qualified::local(SmolStr::new("y")),
        };

        let named_binder_ann = Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: Some(adt_maybe_int.clone()),
            meta: None,
            usage: Some(UsageInfo {
                binding_usage: Some(BindingUsage {
                    binding_id: BindingId(2),
                    max_uses: Some(BigInt::from(0u32)),
                    has_escaping_use_context: Some(false),
                }),
                variable_use: None,
            }),
        };

        let inner_var_binder_ann = Ann {
            source_span: span,
            comments: Vec::new(),
            expr_type: Some(CoreFnType::Int),
            meta: None,
            usage: Some(UsageInfo {
                binding_usage: Some(BindingUsage {
                    binding_id: BindingId(3),
                    max_uses: Some(BigInt::from(1u32)),
                    has_escaping_use_context: Some(true),
                }),
                variable_use: None,
            }),
        };

        let inner_var_z = Expr::Var {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type: Some(CoreFnType::Int),
                meta: None,
                usage: Some(UsageInfo {
                    binding_usage: None,
                    variable_use: Some(VariableUse {
                        binding_id: BindingId(3),
                        last_local_use: LastLocalUse::ProvenLastLocalUse,
                    }),
                }),
            },
            value: Qualified::local(SmolStr::new("z")),
        };

        let case_expr = Expr::Case {
            ann: Ann::with_type(span, Some(CoreFnType::Int)),
            expressions: vec![Expr::App {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: Some(adt_maybe_int.clone()),
                    meta: Some(Meta::IsSyntheticApp),
                    usage: None,
                },
                abstraction: Box::new(Expr::TypeApp {
                    ann: Ann::with_type(
                        span,
                        Some(CoreFnType::Func {
                            args: vec![CoreFnType::Int],
                            ret: Box::new(adt_maybe_int.clone()),
                        }),
                    ),
                    expression: Box::new(Expr::Var {
                        ann: Ann {
                            source_span: span,
                            comments: Vec::new(),
                            expr_type: Some(CoreFnType::Any),
                            meta: Some(Meta::IsConstructor {
                                constructor_type: ConstructorType::SumType,
                                identifiers: vec![SmolStr::new("value0")],
                            }),
                            usage: None,
                        },
                        value: Qualified::by_module(maybe_mod.clone(), SmolStr::new("Just")),
                    }),
                    type_argument: CoreFnType::Int,
                }),
                argument: Box::new(var_x_first),
            }],
            alternatives: vec![
                CaseAlternative {
                    binders: vec![Binder::NamedBinder {
                        ann: named_binder_ann,
                        identifier: SmolStr::new("whole"),
                        binder: Box::new(Binder::ConstructorBinder {
                            ann: Ann {
                                source_span: span,
                                comments: Vec::new(),
                                expr_type: Some(adt_maybe_int),
                                meta: Some(Meta::IsConstructor {
                                    constructor_type: ConstructorType::SumType,
                                    identifiers: vec![SmolStr::new("value0")],
                                }),
                                usage: None,
                            },
                            type_name: Qualified::by_module(
                                maybe_mod.clone(),
                                SmolStr::new("Maybe"),
                            ),
                            constructor_name: Qualified::by_module(
                                maybe_mod.clone(),
                                SmolStr::new("Just"),
                            ),
                            binders: vec![Binder::VarBinder {
                                ann: inner_var_binder_ann,
                                identifier: SmolStr::new("z"),
                            }],
                        }),
                    }],
                    result: CaseResult::Guarded(vec![GuardedExpr {
                        guard: Expr::Literal {
                            ann: Ann::with_type(span, Some(CoreFnType::Boolean)),
                            value: Literal::Boolean(true),
                        },
                        expression: inner_var_z,
                    }]),
                },
                CaseAlternative {
                    binders: vec![Binder::NullBinder {
                        ann: Ann::with_type(span, Some(CoreFnType::Any)),
                    }],
                    result: CaseResult::Unguarded(Expr::Literal {
                        ann: Ann::with_type(span, Some(CoreFnType::Int)),
                        value: Literal::Int(-2147483648),
                    }),
                },
            ],
        };

        let rec_obj = Expr::ObjectUpdate {
            ann: Ann::with_type(span, Some(CoreFnType::Record(Box::new(row_closed.clone())))),
            expression: Box::new(Expr::Literal {
                ann: Ann::with_type(span, Some(CoreFnType::Record(Box::new(row_closed)))),
                value: Literal::Object(vec![
                    (
                        PsString::from("x"),
                        Expr::Literal {
                            ann: Ann::with_type(span, Some(CoreFnType::Int)),
                            value: Literal::Int(1),
                        },
                    ),
                    (
                        lone_surrogate.clone(),
                        Expr::Literal {
                            ann: Ann::with_type(span, Some(CoreFnType::String)),
                            value: Literal::String(lone_surrogate.clone()),
                        },
                    ),
                ]),
            }),
            copy: Some(vec![lone_surrogate]),
            updates: vec![(PsString::from("x"), var_x_last)],
        };

        let accessor = Expr::Accessor {
            ann: Ann::with_type(span, Some(CoreFnType::Int)),
            field_name: PsString::from("x"),
            expression: Box::new(rec_obj),
        };

        let fn_body = Expr::Let {
            ann: Ann {
                source_span: span,
                comments: Vec::new(),
                expr_type: Some(CoreFnType::Int),
                meta: Some(Meta::IsWhere),
                usage: None,
            },
            binds: vec![
                Bind::NonRec(Binding {
                    ann: let_y_ann,
                    identifier: SmolStr::new("y"),
                    expression: case_expr,
                }),
                Bind::Rec(vec![Binding {
                    ann: Ann {
                        source_span: span,
                        comments: Vec::new(),
                        expr_type: Some(CoreFnType::Array(Box::new(CoreFnType::Number))),
                        meta: None,
                        usage: Some(UsageInfo {
                            binding_usage: Some(BindingUsage {
                                binding_id: BindingId(4),
                                max_uses: None,
                                has_escaping_use_context: None,
                            }),
                            variable_use: None,
                        }),
                    },
                    identifier: SmolStr::new("loop"),
                    expression: Expr::Literal {
                        ann: Ann::with_type(
                            span,
                            Some(CoreFnType::Array(Box::new(CoreFnType::Number))),
                        ),
                        value: Literal::Array(vec![Expr::Literal {
                            ann: Ann::with_type(span, Some(CoreFnType::Number)),
                            value: Literal::Number(NumberLiteral(3.5)),
                        }]),
                    },
                }]),
            ],
            expression: Box::new(Expr::Case {
                ann: Ann::with_type(span, Some(CoreFnType::Int)),
                expressions: vec![accessor],
                alternatives: vec![CaseAlternative {
                    binders: vec![Binder::LiteralBinder {
                        ann: Ann::with_type(span, Some(CoreFnType::Int)),
                        literal: Literal::Int(0),
                    }],
                    result: CaseResult::Unguarded(var_y_last),
                }],
            }),
        };

        Module {
            source_span: span,
            comments: vec![
                Comment::LineComment(SmolStr::new(" @inline Synthetic.Full.f always")),
                Comment::BlockComment(SmolStr::new(" block comment ")),
            ],
            module_name: mod_name.clone(),
            module_path: "src/Synthetic/Full.purs".to_owned(),
            imports: vec![
                ModuleImport { ann: Ann::span(span), module_name: prelude.clone() },
                ModuleImport { ann: Ann::span(span), module_name: maybe_mod },
            ],
            exports: vec![
                SmolStr::new("Box"),
                SmolStr::new("Wrap"),
                SmolStr::new("MyClass"),
                SmolStr::new("f"),
                SmolStr::new("extFn"),
            ],
            re_exports,
            foreign: vec![ForeignImport {
                ann: Ann {
                    source_span: span,
                    comments: Vec::new(),
                    expr_type: Some(poly_constrained),
                    meta: Some(Meta::IsForeign),
                    usage: None,
                },
                identifier: SmolStr::new("extFn"),
            }],
            decls: vec![
                Bind::NonRec(Binding {
                    ann: Ann::with_type(span, Some(CoreFnType::Int)),
                    identifier: SmolStr::new("Box"),
                    expression: Expr::Constructor {
                        ann: Ann {
                            source_span: span,
                            comments: Vec::new(),
                            expr_type: Some(CoreFnType::Func {
                                args: vec![CoreFnType::Int],
                                ret: Box::new(CoreFnType::Adt {
                                    fqn: Qualified::by_module(
                                        mod_name.clone(),
                                        SmolStr::new("Box"),
                                    ),
                                    args: Vec::new(),
                                }),
                            }),
                            meta: None,
                            usage: None,
                        },
                        type_name: SmolStr::new("Box"),
                        constructor_name: SmolStr::new("Box"),
                        fields: vec![SmolStr::new("value0")],
                    },
                }),
                Bind::NonRec(Binding {
                    ann: Ann {
                        source_span: span,
                        comments: Vec::new(),
                        expr_type: Some(CoreFnType::Func {
                            args: vec![CoreFnType::Int],
                            ret: Box::new(CoreFnType::Int),
                        }),
                        meta: Some(Meta::IsTypeClassConstructor),
                        usage: None,
                    },
                    identifier: SmolStr::new("Wrap"),
                    expression: Expr::Abs {
                        ann: Ann {
                            source_span: span,
                            comments: Vec::new(),
                            expr_type: Some(CoreFnType::Func {
                                args: vec![CoreFnType::Int],
                                ret: Box::new(CoreFnType::Int),
                            }),
                            meta: Some(Meta::IsNewtype),
                            usage: Some(UsageInfo {
                                binding_usage: Some(BindingUsage {
                                    binding_id: BindingId(10),
                                    max_uses: Some(BigInt::from(1u32)),
                                    has_escaping_use_context: Some(true),
                                }),
                                variable_use: None,
                            }),
                        },
                        argument: SmolStr::new("x"),
                        body: Box::new(Expr::Var {
                            ann: Ann {
                                source_span: span,
                                comments: Vec::new(),
                                expr_type: Some(CoreFnType::Int),
                                meta: None,
                                usage: Some(UsageInfo {
                                    binding_usage: None,
                                    variable_use: Some(VariableUse {
                                        binding_id: BindingId(10),
                                        last_local_use: LastLocalUse::ProvenLastLocalUse,
                                    }),
                                }),
                            },
                            value: Qualified::local(SmolStr::new("x")),
                        }),
                    },
                }),
                Bind::NonRec(Binding {
                    ann: Ann::with_type(
                        span,
                        Some(CoreFnType::Func {
                            args: vec![CoreFnType::Int],
                            ret: Box::new(CoreFnType::Int),
                        }),
                    ),
                    identifier: SmolStr::new("f"),
                    expression: Expr::Abs {
                        ann: abs_ann,
                        argument: SmolStr::new("x"),
                        body: Box::new(fn_body),
                    },
                }),
                Bind::NonRec(Binding {
                    ann: Ann::with_type(span, Some(CoreFnType::Char)),
                    identifier: SmolStr::new("ch"),
                    expression: Expr::Literal {
                        ann: Ann::with_type(span, Some(CoreFnType::Char)),
                        value: Literal::Char('a'),
                    },
                }),
            ],
            data_decls: vec![DataDecl {
                name: SmolStr::new("Box"),
                type_vars: Vec::new(),
                constructors: vec![DataConstructor {
                    name: SmolStr::new("Box"),
                    fields: vec![CoreFnType::Int],
                }],
            }],
            class_decls: vec![ClassDecl {
                name: SmolStr::new("MyClass"),
                type_vars: vec![SmolStr::new("a")],
                superclasses: vec![ConstraintType {
                    class_name: Qualified::by_module(prelude, SmolStr::new("Show")),
                    args: vec![CoreFnType::TypeVar(SmolStr::new("a"))],
                }],
                methods: vec![ClassMethod {
                    name: SmolStr::new("myMethod"),
                    method_type: CoreFnType::Func {
                        args: vec![CoreFnType::TypeVar(SmolStr::new("a"))],
                        ret: Box::new(CoreFnType::String),
                    },
                }],
            }],
        }
    }

    #[test]
    fn serializes_deterministic_full_module() {
        let module = synthetic_full_module();
        let first = module_to_json_string("0.15.17", &module);
        let second = module_to_json_string("0.15.17", &module);
        assert_eq!(first, second);

        let value = module_to_json("0.15.17", &module);
        assert_eq!(value["builtWith"], "0.15.17");
        assert!(value["typeTable"].as_array().unwrap().len() >= 15);
        assert_eq!(value["dataDecls"][0]["name"], "Box");
        assert_eq!(value["dataDecls"][0]["typeName"], "Box");
        assert_eq!(value["dataDecls"][0]["constructors"][0]["name"], "Box");
        assert_eq!(value["dataDecls"][0]["constructors"][0]["constructorName"], "Box");
        assert_eq!(value["classDecls"][0]["name"], "MyClass");
        assert!(value["foreignAnnotations"]["extFn"]["type"].is_u64());
        assert_eq!(value["reExports"]["Prelude"][0], "show");
    }

    #[test]
    fn encodes_lone_surrogate_ps_string_as_utf16_array() {
        let valid = PsString::from("hello 🌍");
        assert!(valid.to_json_value().is_string());

        let invalid = PsString::from_code_units(vec![0x0041, 0xD800, 0x0042]);
        let encoded = invalid.to_json_value();
        assert_eq!(encoded, serde_json::json!([65, 55296, 66]));
    }
}
