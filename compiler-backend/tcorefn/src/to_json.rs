use std::collections::BTreeMap;

use num_bigint::BigInt;
use serde_json::{Map, Number, Value, json};

use crate::ast::{
    Ann, Bind, Binder, Binding, CaseAlternative, CaseResult, ClassDecl, ClassMethod, Comment,
    DataConstructor, DataDecl, Expr, ForeignImport, GuardedExpr, Literal, Module, ModuleImport,
    SourceSpan,
};
use crate::meta::{ConstructorType, Meta};
use crate::ps_string::PsString;
use crate::types::{ConstraintType, CoreFnType, ModuleName, Qualified, QualifiedBy, SourcePos};
use crate::usage::{BindingUsage, LastLocalUse, UsageInfo, VariableUse};

struct TypeTableBuilder {
    index: BTreeMap<CoreFnType, usize>,
    entries: Vec<Option<Value>>,
}

impl TypeTableBuilder {
    fn new() -> TypeTableBuilder {
        TypeTableBuilder { index: BTreeMap::new(), entries: Vec::new() }
    }

    fn intern(&mut self, ty: &CoreFnType) -> usize {
        if let Some(&tid) = self.index.get(ty) {
            return tid;
        }
        let tid = self.entries.len();
        self.index.insert(ty.clone(), tid);
        self.entries.push(None);
        let value = self.encode_type(ty);
        self.entries[tid] = Some(value);
        tid
    }

    fn encode_type(&mut self, ty: &CoreFnType) -> Value {
        match ty {
            CoreFnType::Int => json!({ "type": "Int" }),
            CoreFnType::Number => json!({ "type": "Number" }),
            CoreFnType::String => json!({ "type": "String" }),
            CoreFnType::Boolean => json!({ "type": "Boolean" }),
            CoreFnType::Char => json!({ "type": "Char" }),
            CoreFnType::Unit => json!({ "type": "Unit" }),
            CoreFnType::Any => json!({ "type": "Any" }),
            CoreFnType::TypeLevelString(value) => {
                json!({ "type": "TypeLevelString", "value": value.to_json_value() })
            }
            CoreFnType::Array(element) => {
                let element_id = self.intern(element);
                json!({ "type": "Array", "element": element_id })
            }
            CoreFnType::TypeVar(name) => {
                json!({ "type": "TypeVar", "name": name.as_str() })
            }
            CoreFnType::Adt { fqn, args } => {
                let owned_parts: Vec<String> =
                    fqn.fqn_parts().into_iter().map(|s| s.to_string()).collect();
                let arg_ids: Vec<usize> = args.iter().map(|arg| self.intern(arg)).collect();
                json!({ "type": "Adt", "fqn": owned_parts, "args": arg_ids })
            }
            CoreFnType::TypeApp { constructor, args } => {
                let constructor_id = self.intern(constructor);
                let arg_ids: Vec<usize> = args.iter().map(|arg| self.intern(arg)).collect();
                json!({ "type": "TypeApp", "constructor": constructor_id, "args": arg_ids })
            }
            CoreFnType::Func { args, ret } => {
                let arg_ids: Vec<usize> = args.iter().map(|arg| self.intern(arg)).collect();
                let ret_id = self.intern(ret);
                json!({ "type": "Func", "args": arg_ids, "ret": ret_id })
            }
            CoreFnType::Row { fields, tail } => {
                let encoded_fields: Vec<Value> = fields
                    .iter()
                    .map(|field| {
                        let field_type_id = self.intern(&field.field_type);
                        json!({ "label": field.label.to_json_value(), "type": field_type_id })
                    })
                    .collect();
                let encoded_tail = match tail {
                    Some(tail_ty) => Value::from(self.intern(tail_ty)),
                    None => Value::Null,
                };
                json!({ "type": "Row", "fields": encoded_fields, "tail": encoded_tail })
            }
            CoreFnType::Record(row) => {
                let row_id = self.intern(row);
                json!({ "type": "Record", "row": row_id })
            }
            CoreFnType::ForAll { vars, body } => {
                let body_id = self.intern(body);
                let var_names: Vec<&str> = vars.iter().map(|v| v.as_str()).collect();
                json!({ "type": "ForAll", "vars": var_names, "body": body_id })
            }
            CoreFnType::ConstrainedType { constraints, body } => {
                let encoded_constraints: Vec<Value> = constraints
                    .iter()
                    .map(|constraint| self.encode_constraint(constraint))
                    .collect();
                let body_id = self.intern(body);
                json!({
                    "type": "ConstrainedType",
                    "constraints": encoded_constraints,
                    "body": body_id,
                })
            }
        }
    }

    fn encode_constraint(&mut self, constraint: &ConstraintType) -> Value {
        let parts: Vec<String> =
            constraint.class_name.fqn_parts().into_iter().map(|s| s.to_string()).collect();
        let arg_ids: Vec<usize> = constraint.args.iter().map(|arg| self.intern(arg)).collect();
        json!({ "fqn": parts, "args": arg_ids })
    }

    fn finish(self) -> Vec<Value> {
        self.entries
            .into_iter()
            .map(|entry| entry.expect("invariant violated: unpopulated typeTable entry"))
            .collect()
    }
}

pub fn module_to_json(version: &str, module: &Module) -> Value {
    let mut table = TypeTableBuilder::new();

    let decls: Vec<Value> = module.decls.iter().map(|bind| bind_to_json(&mut table, bind)).collect();

    let mut foreign_annotations = Map::new();
    for ForeignImport { ann, identifier } in &module.foreign {
        let encoded = ann_to_json(&mut table, ann);
        foreign_annotations.insert(identifier.to_string(), encoded);
    }

    let imports: Vec<Value> =
        module.imports.iter().map(|import| import_to_json(&mut table, import)).collect();

    let data_decls: Vec<Value> =
        module.data_decls.iter().map(|decl| data_decl_to_json(&mut table, decl)).collect();

    let class_decls: Vec<Value> =
        module.class_decls.iter().map(|decl| class_decl_to_json(&mut table, decl)).collect();

    let exports: Vec<&str> = module.exports.iter().map(|ident| ident.as_str()).collect();
    let foreign: Vec<&str> = module.foreign.iter().map(|item| item.identifier.as_str()).collect();

    let mut re_exports = Map::new();
    for (module_name, idents) in &module.re_exports {
        let values: Vec<Value> = idents.iter().map(|ident| Value::from(ident.as_str())).collect();
        re_exports.insert(module_name.dotted(), Value::Array(values));
    }

    let comments: Vec<Value> = module.comments.iter().map(comment_to_json).collect();
    let type_table = table.finish();

    let mut root = Map::new();
    root.insert("sourceSpan".to_owned(), source_span_to_json(module.source_span));
    root.insert("moduleName".to_owned(), module_name_to_json(&module.module_name));
    root.insert("modulePath".to_owned(), Value::from(module.module_path.as_str()));
    root.insert("imports".to_owned(), Value::Array(imports));
    root.insert("exports".to_owned(), json!(exports));
    root.insert("reExports".to_owned(), Value::Object(re_exports));
    root.insert("foreign".to_owned(), json!(foreign));
    root.insert("foreignAnnotations".to_owned(), Value::Object(foreign_annotations));
    root.insert("decls".to_owned(), Value::Array(decls));
    root.insert("dataDecls".to_owned(), Value::Array(data_decls));
    root.insert("classDecls".to_owned(), Value::Array(class_decls));
    root.insert("builtWith".to_owned(), Value::from(version));
    root.insert("comments".to_owned(), Value::Array(comments));
    root.insert("typeTable".to_owned(), Value::Array(type_table));
    Value::Object(root)
}

pub fn module_to_json_string(version: &str, module: &Module) -> String {
    serde_json::to_string(&module_to_json(version, module))
        .expect("invariant violated: CoreFn JSON serialization failed")
}

fn source_pos_to_json(pos: SourcePos) -> Value {
    json!([pos.line, pos.column])
}

fn source_span_to_json(span: SourceSpan) -> Value {
    json!({
        "start": source_pos_to_json(span.start),
        "end": source_pos_to_json(span.end),
    })
}

fn module_name_to_json(module_name: &ModuleName) -> Value {
    let segments: Vec<&str> = module_name.segments().iter().map(|s| s.as_str()).collect();
    json!(segments)
}

fn qualified_to_json(qualified: &Qualified) -> Value {
    match &qualified.qualifier {
        QualifiedBy::ModuleName(module_name) => json!({
            "moduleName": module_name_to_json(module_name),
            "identifier": qualified.identifier.as_str(),
        }),
        QualifiedBy::SourcePos(pos) => json!({
            "sourcePos": source_pos_to_json(*pos),
            "identifier": qualified.identifier.as_str(),
        }),
    }
}

fn comment_to_json(comment: &Comment) -> Value {
    match comment {
        Comment::LineComment(text) => json!({ "LineComment": text.as_str() }),
        Comment::BlockComment(text) => json!({ "BlockComment": text.as_str() }),
    }
}

fn meta_to_json(meta: &Meta) -> Value {
    match meta {
        Meta::IsConstructor { constructor_type, identifiers } => {
            let ct = match constructor_type {
                ConstructorType::ProductType => "ProductType",
                ConstructorType::SumType => "SumType",
            };
            let idents: Vec<&str> = identifiers.iter().map(|s| s.as_str()).collect();
            json!({
                "metaType": "IsConstructor",
                "constructorType": ct,
                "identifiers": idents,
            })
        }
        Meta::IsNewtype => json!({ "metaType": "IsNewtype" }),
        Meta::IsTypeClassConstructor => json!({ "metaType": "IsTypeClassConstructor" }),
        Meta::IsForeign => json!({ "metaType": "IsForeign" }),
        Meta::IsWhere => json!({ "metaType": "IsWhere" }),
        Meta::IsSyntheticApp => json!({ "metaType": "IsSyntheticApp" }),
    }
}

fn bigint_to_json(value: &BigInt) -> Value {
    if let Ok(u) = u64::try_from(value) {
        return Value::from(u);
    }
    if let Ok(i) = i64::try_from(value) {
        return Value::from(i);
    }
    serde_json::from_str::<Value>(&value.to_string()).unwrap_or(Value::Null)
}

fn ann_to_json(table: &mut TypeTableBuilder, ann: &Ann) -> Value {
    let type_val = match &ann.expr_type {
        Some(ty) => Value::from(table.intern(ty)),
        None => Value::Null,
    };
    let meta_val = match &ann.meta {
        Some(meta) => meta_to_json(meta),
        None => Value::Null,
    };
    let mut obj = Map::new();
    obj.insert("sourceSpan".to_owned(), source_span_to_json(ann.source_span));
    obj.insert("type".to_owned(), type_val);
    obj.insert("meta".to_owned(), meta_val);
    if let Some(usage) = &ann.usage {
        insert_usage_fields(&mut obj, usage);
    }
    Value::Object(obj)
}

fn insert_usage_fields(obj: &mut Map<String, Value>, usage: &UsageInfo) {
    if let Some(BindingUsage { binding_id, max_uses, has_escaping_use_context }) =
        &usage.binding_usage
    {
        let max_uses_val = match max_uses {
            Some(bound) => bigint_to_json(bound),
            None => Value::Null,
        };
        let escaping_val = match has_escaping_use_context {
            Some(flag) => Value::Bool(*flag),
            None => Value::Null,
        };
        obj.insert(
            "bindingUsage".to_owned(),
            json!({
                "bindingId": binding_id.0,
                "maxUses": max_uses_val,
                "hasEscapingUseContext": escaping_val,
            }),
        );
    }
    if let Some(VariableUse { binding_id, last_local_use }) = &usage.variable_use {
        let last_val = match last_local_use {
            LastLocalUse::ProvenLastLocalUse => Value::Bool(true),
            LastLocalUse::UnknownLastLocalUse => Value::Null,
        };
        obj.insert(
            "variableUse".to_owned(),
            json!({
                "bindingId": binding_id.0,
                "lastLocalUse": last_val,
            }),
        );
    }
}

fn import_to_json(table: &mut TypeTableBuilder, import: &ModuleImport) -> Value {
    let ann = ann_to_json(table, &import.ann);
    json!({
        "annotation": ann,
        "moduleName": module_name_to_json(&import.module_name),
    })
}

fn data_decl_to_json(table: &mut TypeTableBuilder, decl: &DataDecl) -> Value {
    let constructors: Vec<Value> =
        decl.constructors.iter().map(|ctor| data_constructor_to_json(table, ctor)).collect();
    let vars: Vec<&str> = decl.type_vars.iter().map(|v| v.as_str()).collect();
    json!({
        "name": decl.name.as_str(),
        "typeName": decl.name.as_str(),
        "vars": vars,
        "typeVars": vars,
        "constructors": constructors,
    })
}

fn data_constructor_to_json(table: &mut TypeTableBuilder, ctor: &DataConstructor) -> Value {
    let fields: Vec<usize> = ctor.fields.iter().map(|ty| table.intern(ty)).collect();
    json!({
        "name": ctor.name.as_str(),
        "constructorName": ctor.name.as_str(),
        "fields": fields,
        "fieldTypes": fields,
    })
}

fn class_decl_to_json(table: &mut TypeTableBuilder, decl: &ClassDecl) -> Value {
    let superclasses: Vec<Value> =
        decl.superclasses.iter().map(|sc| table.encode_constraint(sc)).collect();
    let methods: Vec<Value> = decl
        .methods
        .iter()
        .map(|ClassMethod { name, method_type }| {
            let ty_id = table.intern(method_type);
            json!({ "name": name.as_str(), "type": ty_id })
        })
        .collect();
    let vars: Vec<&str> = decl.type_vars.iter().map(|v| v.as_str()).collect();
    json!({
        "name": decl.name.as_str(),
        "vars": vars,
        "superclasses": superclasses,
        "methods": methods,
    })
}

fn bind_to_json(table: &mut TypeTableBuilder, bind: &Bind) -> Value {
    match bind {
        Bind::NonRec(Binding { ann, identifier, expression }) => {
            let ann_val = ann_to_json(table, ann);
            let expr_val = expr_to_json(table, expression);
            json!({
                "bindType": "NonRec",
                "annotation": ann_val,
                "identifier": identifier.as_str(),
                "expression": expr_val,
            })
        }
        Bind::Rec(bindings) => {
            let encoded: Vec<Value> = bindings
                .iter()
                .map(|Binding { ann, identifier, expression }| {
                    let ann_val = ann_to_json(table, ann);
                    let expr_val = expr_to_json(table, expression);
                    json!({
                        "identifier": identifier.as_str(),
                        "annotation": ann_val,
                        "expression": expr_val,
                    })
                })
                .collect();
            json!({
                "bindType": "Rec",
                "binds": encoded,
            })
        }
    }
}

fn number_to_json(value: f64) -> Value {
    Number::from_f64(value).map(Value::Number).unwrap_or(Value::Null)
}

fn record_to_json<T, F>(table: &mut TypeTableBuilder, fields: &[(PsString, T)], mut encode: F) -> Value
where
    F: FnMut(&mut TypeTableBuilder, &T) -> Value,
{
    let encoded: Vec<Value> = fields
        .iter()
        .map(|(label, value)| Value::Array(vec![label.to_json_value(), encode(table, value)]))
        .collect();
    Value::Array(encoded)
}

fn literal_to_json<T, F>(table: &mut TypeTableBuilder, literal: &Literal<T>, mut encode: F) -> Value
where
    F: FnMut(&mut TypeTableBuilder, &T) -> Value,
{
    match literal {
        Literal::Int(value) => json!({ "literalType": "IntLiteral", "value": value }),
        Literal::Number(value) => {
            json!({ "literalType": "NumberLiteral", "value": number_to_json(value.0) })
        }
        Literal::String(value) => {
            json!({ "literalType": "StringLiteral", "value": value.to_json_value() })
        }
        Literal::Char(value) => {
            let mut buf = [0u8; 4];
            let s = value.encode_utf8(&mut buf);
            json!({ "literalType": "CharLiteral", "value": s })
        }
        Literal::Boolean(value) => json!({ "literalType": "BooleanLiteral", "value": value }),
        Literal::Array(items) => {
            let encoded: Vec<Value> = items.iter().map(|item| encode(table, item)).collect();
            json!({ "literalType": "ArrayLiteral", "value": encoded })
        }
        Literal::Object(fields) => {
            let encoded = record_to_json(table, fields, encode);
            json!({ "literalType": "ObjectLiteral", "value": encoded })
        }
    }
}

fn expr_to_json(table: &mut TypeTableBuilder, expr: &Expr) -> Value {
    match expr {
        Expr::Var { ann, value } => {
            let ann_val = ann_to_json(table, ann);
            json!({
                "type": "Var",
                "annotation": ann_val,
                "value": qualified_to_json(value),
            })
        }
        Expr::Literal { ann, value } => {
            let ann_val = ann_to_json(table, ann);
            let lit_val = literal_to_json(table, value, expr_to_json);
            json!({
                "type": "Literal",
                "annotation": ann_val,
                "value": lit_val,
            })
        }
        Expr::Constructor { ann, type_name, constructor_name, fields } => {
            let ann_val = ann_to_json(table, ann);
            let field_names: Vec<&str> = fields.iter().map(|f| f.as_str()).collect();
            json!({
                "type": "Constructor",
                "annotation": ann_val,
                "typeName": type_name.as_str(),
                "name": constructor_name.as_str(),
                "constructorName": constructor_name.as_str(),
                "fields": field_names,
                "fieldNames": field_names,
            })
        }
        Expr::Accessor { ann, field_name, expression } => {
            let ann_val = ann_to_json(table, ann);
            let expr_val = expr_to_json(table, expression);
            json!({
                "type": "Accessor",
                "annotation": ann_val,
                "fieldName": field_name.to_json_value(),
                "expression": expr_val,
            })
        }
        Expr::ObjectUpdate { ann, expression, copy, updates } => {
            let ann_val = ann_to_json(table, ann);
            let expr_val = expr_to_json(table, expression);
            let copy_val = match copy {
                Some(labels) => Value::Array(labels.iter().map(PsString::to_json_value).collect()),
                None => Value::Null,
            };
            let updates_val = record_to_json(table, updates, expr_to_json);
            json!({
                "type": "ObjectUpdate",
                "annotation": ann_val,
                "expression": expr_val,
                "copy": copy_val,
                "updates": updates_val,
            })
        }
        Expr::Abs { ann, argument, body } => {
            let ann_val = ann_to_json(table, ann);
            let body_val = expr_to_json(table, body);
            json!({
                "type": "Abs",
                "annotation": ann_val,
                "argument": argument.as_str(),
                "body": body_val,
            })
        }
        Expr::App { ann, abstraction, argument } => {
            let ann_val = ann_to_json(table, ann);
            let abs_val = expr_to_json(table, abstraction);
            let arg_val = expr_to_json(table, argument);
            json!({
                "type": "App",
                "annotation": ann_val,
                "abstraction": abs_val,
                "argument": arg_val,
            })
        }
        Expr::TypeApp { ann, expression, type_argument } => {
            let ann_val = ann_to_json(table, ann);
            let expr_val = expr_to_json(table, expression);
            let type_arg_id = table.intern(type_argument);
            json!({
                "type": "TypeApp",
                "annotation": ann_val,
                "expression": expr_val,
                "typeArgument": type_arg_id,
            })
        }
        Expr::Case { ann, expressions, alternatives } => {
            let ann_val = ann_to_json(table, ann);
            let exprs_val: Vec<Value> =
                expressions.iter().map(|expr| expr_to_json(table, expr)).collect();
            let alts_val: Vec<Value> =
                alternatives.iter().map(|alt| case_alternative_to_json(table, alt)).collect();
            json!({
                "type": "Case",
                "annotation": ann_val,
                "caseExpressions": exprs_val,
                "caseAlternatives": alts_val,
            })
        }
        Expr::Let { ann, binds, expression } => {
            let ann_val = ann_to_json(table, ann);
            let binds_val: Vec<Value> =
                binds.iter().map(|bind| bind_to_json(table, bind)).collect();
            let expr_val = expr_to_json(table, expression);
            json!({
                "type": "Let",
                "annotation": ann_val,
                "binds": binds_val,
                "expression": expr_val,
            })
        }
    }
}

fn case_alternative_to_json(table: &mut TypeTableBuilder, alt: &CaseAlternative) -> Value {
    let binders: Vec<Value> =
        alt.binders.iter().map(|binder| binder_to_json(table, binder)).collect();
    match &alt.result {
        CaseResult::Guarded(guards) => {
            let encoded: Vec<Value> = guards
                .iter()
                .map(|GuardedExpr { guard, expression }| {
                    let guard_val = expr_to_json(table, guard);
                    let expr_val = expr_to_json(table, expression);
                    json!({ "guard": guard_val, "expression": expr_val })
                })
                .collect();
            json!({
                "binders": binders,
                "isGuarded": true,
                "expressions": encoded,
            })
        }
        CaseResult::Unguarded(expression) => {
            let expr_val = expr_to_json(table, expression);
            json!({
                "binders": binders,
                "isGuarded": false,
                "expression": expr_val,
            })
        }
    }
}

fn binder_to_json(table: &mut TypeTableBuilder, binder: &Binder) -> Value {
    match binder {
        Binder::VarBinder { ann, identifier } => {
            let ann_val = ann_to_json(table, ann);
            json!({
                "binderType": "VarBinder",
                "annotation": ann_val,
                "identifier": identifier.as_str(),
            })
        }
        Binder::NullBinder { ann } => {
            let ann_val = ann_to_json(table, ann);
            json!({
                "binderType": "NullBinder",
                "annotation": ann_val,
            })
        }
        Binder::LiteralBinder { ann, literal } => {
            let ann_val = ann_to_json(table, ann);
            let lit_val = literal_to_json(table, literal, binder_to_json);
            json!({
                "binderType": "LiteralBinder",
                "annotation": ann_val,
                "literal": lit_val,
            })
        }
        Binder::ConstructorBinder { ann, type_name, constructor_name, binders } => {
            let ann_val = ann_to_json(table, ann);
            let encoded_binders: Vec<Value> =
                binders.iter().map(|b| binder_to_json(table, b)).collect();
            let ctor_val = qualified_to_json(constructor_name);
            json!({
                "binderType": "ConstructorBinder",
                "annotation": ann_val,
                "typeName": qualified_to_json(type_name),
                "name": ctor_val,
                "constructorName": qualified_to_json(constructor_name),
                "binders": encoded_binders,
            })
        }
        Binder::NamedBinder { ann, identifier, binder } => {
            let ann_val = ann_to_json(table, ann);
            let inner_val = binder_to_json(table, binder);
            json!({
                "binderType": "NamedBinder",
                "annotation": ann_val,
                "identifier": identifier.as_str(),
                "binder": inner_val,
            })
        }
    }
}
