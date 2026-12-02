use num_bigint::BigInt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingUsage {
    pub binding_id: BindingId,
    pub max_uses: Option<BigInt>,
    pub has_escaping_use_context: Option<bool>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LastLocalUse {
    ProvenLastLocalUse,
    UnknownLastLocalUse,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VariableUse {
    pub binding_id: BindingId,
    pub last_local_use: LastLocalUse,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UsageInfo {
    pub binding_usage: Option<BindingUsage>,
    pub variable_use: Option<VariableUse>,
}

impl UsageInfo {
    pub fn is_empty(&self) -> bool {
        self.binding_usage.is_none() && self.variable_use.is_none()
    }
}
