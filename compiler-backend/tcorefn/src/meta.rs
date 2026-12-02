use smol_str::SmolStr;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConstructorType {
    ProductType,
    SumType,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Meta {
    IsConstructor { constructor_type: ConstructorType, identifiers: Vec<SmolStr> },
    IsNewtype,
    IsTypeClassConstructor,
    IsForeign,
    IsWhere,
    IsSyntheticApp,
}
