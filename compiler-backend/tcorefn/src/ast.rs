use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

use smol_str::SmolStr;

use crate::meta::Meta;
use crate::ps_string::PsString;
use crate::types::{ConstraintType, CoreFnType, ModuleName, Qualified, SourcePos};
use crate::usage::UsageInfo;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceSpan {
    pub start: SourcePos,
    pub end: SourcePos,
}

impl SourceSpan {
    pub fn new(start: SourcePos, end: SourcePos) -> SourceSpan {
        SourceSpan { start, end }
    }

    pub fn empty() -> SourceSpan {
        SourceSpan { start: SourcePos::zero(), end: SourcePos::zero() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Comment {
    LineComment(SmolStr),
    BlockComment(SmolStr),
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Ann {
    pub source_span: SourceSpan,
    pub comments: Vec<Comment>,
    pub expr_type: Option<CoreFnType>,
    pub meta: Option<Meta>,
    pub usage: Option<UsageInfo>,
}

impl Ann {
    pub fn span(source_span: SourceSpan) -> Ann {
        Ann { source_span, comments: Vec::new(), expr_type: None, meta: None, usage: None }
    }

    pub fn with_type(source_span: SourceSpan, expr_type: Option<CoreFnType>) -> Ann {
        Ann { source_span, comments: Vec::new(), expr_type, meta: None, usage: None }
    }

    pub fn empty() -> Ann {
        Ann::span(SourceSpan::empty())
    }
}

#[derive(Debug, Clone, Copy)]
pub struct NumberLiteral(pub f64);

impl PartialEq for NumberLiteral {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for NumberLiteral {}

impl Hash for NumberLiteral {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Literal<T> {
    Int(i64),
    Number(NumberLiteral),
    String(PsString),
    Char(char),
    Boolean(bool),
    Array(Vec<T>),
    Object(Vec<(PsString, T)>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Binder {
    NullBinder {
        ann: Ann,
    },
    LiteralBinder {
        ann: Ann,
        literal: Literal<Binder>,
    },
    VarBinder {
        ann: Ann,
        identifier: SmolStr,
    },
    ConstructorBinder {
        ann: Ann,
        type_name: Qualified,
        constructor_name: Qualified,
        binders: Vec<Binder>,
    },
    NamedBinder {
        ann: Ann,
        identifier: SmolStr,
        binder: Box<Binder>,
    },
}

impl Binder {
    pub fn annotation(&self) -> &Ann {
        match self {
            Binder::NullBinder { ann }
            | Binder::LiteralBinder { ann, .. }
            | Binder::VarBinder { ann, .. }
            | Binder::ConstructorBinder { ann, .. }
            | Binder::NamedBinder { ann, .. } => ann,
        }
    }

    pub fn annotation_mut(&mut self) -> &mut Ann {
        match self {
            Binder::NullBinder { ann }
            | Binder::LiteralBinder { ann, .. }
            | Binder::VarBinder { ann, .. }
            | Binder::ConstructorBinder { ann, .. }
            | Binder::NamedBinder { ann, .. } => ann,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GuardedExpr {
    pub guard: Expr,
    pub expression: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CaseResult {
    Guarded(Vec<GuardedExpr>),
    Unguarded(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CaseAlternative {
    pub binders: Vec<Binder>,
    pub result: CaseResult,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Binding {
    pub ann: Ann,
    pub identifier: SmolStr,
    pub expression: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Bind {
    NonRec(Binding),
    Rec(Vec<Binding>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Literal {
        ann: Ann,
        value: Literal<Expr>,
    },
    Constructor {
        ann: Ann,
        type_name: SmolStr,
        constructor_name: SmolStr,
        fields: Vec<SmolStr>,
    },
    Accessor {
        ann: Ann,
        field_name: PsString,
        expression: Box<Expr>,
    },
    ObjectUpdate {
        ann: Ann,
        expression: Box<Expr>,
        copy: Option<Vec<PsString>>,
        updates: Vec<(PsString, Expr)>,
    },
    Abs {
        ann: Ann,
        argument: SmolStr,
        body: Box<Expr>,
    },
    App {
        ann: Ann,
        abstraction: Box<Expr>,
        argument: Box<Expr>,
    },
    Var {
        ann: Ann,
        value: Qualified,
    },
    Case {
        ann: Ann,
        expressions: Vec<Expr>,
        alternatives: Vec<CaseAlternative>,
    },
    Let {
        ann: Ann,
        binds: Vec<Bind>,
        expression: Box<Expr>,
    },
    TypeApp {
        ann: Ann,
        expression: Box<Expr>,
        type_argument: CoreFnType,
    },
}

impl Expr {
    pub fn annotation(&self) -> &Ann {
        match self {
            Expr::Literal { ann, .. }
            | Expr::Constructor { ann, .. }
            | Expr::Accessor { ann, .. }
            | Expr::ObjectUpdate { ann, .. }
            | Expr::Abs { ann, .. }
            | Expr::App { ann, .. }
            | Expr::Var { ann, .. }
            | Expr::Case { ann, .. }
            | Expr::Let { ann, .. }
            | Expr::TypeApp { ann, .. } => ann,
        }
    }

    pub fn annotation_mut(&mut self) -> &mut Ann {
        match self {
            Expr::Literal { ann, .. }
            | Expr::Constructor { ann, .. }
            | Expr::Accessor { ann, .. }
            | Expr::ObjectUpdate { ann, .. }
            | Expr::Abs { ann, .. }
            | Expr::App { ann, .. }
            | Expr::Var { ann, .. }
            | Expr::Case { ann, .. }
            | Expr::Let { ann, .. }
            | Expr::TypeApp { ann, .. } => ann,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataConstructor {
    pub name: SmolStr,
    pub fields: Vec<CoreFnType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataDecl {
    pub name: SmolStr,
    pub type_vars: Vec<SmolStr>,
    pub constructors: Vec<DataConstructor>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassMethod {
    pub name: SmolStr,
    pub method_type: CoreFnType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassDecl {
    pub name: SmolStr,
    pub type_vars: Vec<SmolStr>,
    pub superclasses: Vec<ConstraintType>,
    pub methods: Vec<ClassMethod>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleImport {
    pub ann: Ann,
    pub module_name: ModuleName,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignImport {
    pub ann: Ann,
    pub identifier: SmolStr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub source_span: SourceSpan,
    pub comments: Vec<Comment>,
    pub module_name: ModuleName,
    pub module_path: String,
    pub imports: Vec<ModuleImport>,
    pub exports: Vec<SmolStr>,
    pub re_exports: BTreeMap<ModuleName, Vec<SmolStr>>,
    pub foreign: Vec<ForeignImport>,
    pub decls: Vec<Bind>,
    pub data_decls: Vec<DataDecl>,
    pub class_decls: Vec<ClassDecl>,
}
