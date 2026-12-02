use smol_str::SmolStr;

use crate::ps_string::PsString;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourcePos {
    pub line: u32,
    pub column: u32,
}

impl SourcePos {
    pub fn new(line: u32, column: u32) -> SourcePos {
        SourcePos { line, column }
    }

    pub fn zero() -> SourcePos {
        SourcePos { line: 0, column: 0 }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleName {
    segments: Vec<SmolStr>,
}

impl ModuleName {
    pub fn new(segments: Vec<SmolStr>) -> ModuleName {
        ModuleName { segments }
    }

    pub fn parse(dotted: &str) -> ModuleName {
        let segments = dotted.split('.').map(SmolStr::new).collect();
        ModuleName { segments }
    }

    pub fn segments(&self) -> &[SmolStr] {
        &self.segments
    }

    pub fn dotted(&self) -> String {
        self.segments.iter().map(SmolStr::as_str).collect::<Vec<_>>().join(".")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QualifiedBy {
    ModuleName(ModuleName),
    SourcePos(SourcePos),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Qualified {
    pub qualifier: QualifiedBy,
    pub identifier: SmolStr,
}

impl Qualified {
    pub fn by_module(module_name: ModuleName, identifier: SmolStr) -> Qualified {
        Qualified { qualifier: QualifiedBy::ModuleName(module_name), identifier }
    }

    pub fn local(identifier: SmolStr) -> Qualified {
        Qualified { qualifier: QualifiedBy::SourcePos(SourcePos::zero()), identifier }
    }

    pub fn by_source_pos(pos: SourcePos, identifier: SmolStr) -> Qualified {
        Qualified { qualifier: QualifiedBy::SourcePos(pos), identifier }
    }

    pub fn fqn_parts(&self) -> Vec<SmolStr> {
        match &self.qualifier {
            QualifiedBy::ModuleName(module_name) => {
                let mut parts = Vec::with_capacity(module_name.segments().len() + 1);
                parts.extend(module_name.segments().iter().cloned());
                parts.push(SmolStr::clone(&self.identifier));
                parts
            }
            QualifiedBy::SourcePos(_) => vec![SmolStr::clone(&self.identifier)],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowFieldType {
    pub label: PsString,
    pub field_type: CoreFnType,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConstraintType {
    pub class_name: Qualified,
    pub args: Vec<CoreFnType>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreFnType {
    Int,
    Number,
    String,
    Boolean,
    Char,
    Unit,
    Any,
    TypeLevelString(PsString),
    Array(Box<CoreFnType>),
    TypeVar(SmolStr),
    Adt { fqn: Qualified, args: Vec<CoreFnType> },
    TypeApp { constructor: Box<CoreFnType>, args: Vec<CoreFnType> },
    Func { args: Vec<CoreFnType>, ret: Box<CoreFnType> },
    Row { fields: Vec<RowFieldType>, tail: Option<Box<CoreFnType>> },
    Record(Box<CoreFnType>),
    ForAll { vars: Vec<SmolStr>, body: Box<CoreFnType> },
    ConstrainedType { constraints: Vec<ConstraintType>, body: Box<CoreFnType> },
}
