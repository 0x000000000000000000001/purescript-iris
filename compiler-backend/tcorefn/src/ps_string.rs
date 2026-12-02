use serde_json::Value;
use smol_str::SmolStr;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct PsString {
    units: Vec<u16>,
}

impl PsString {
    pub fn from_code_units(units: Vec<u16>) -> PsString {
        PsString { units }
    }

    pub fn from_utf8(text: &str) -> PsString {
        PsString { units: text.encode_utf16().collect() }
    }

    pub fn as_code_units(&self) -> &[u16] {
        &self.units
    }

    pub fn decode_utf8(&self) -> Option<String> {
        String::from_utf16(&self.units).ok()
    }

    pub fn to_json_value(&self) -> Value {
        match self.decode_utf8() {
            Some(text) => Value::String(text),
            None => Value::Array(self.units.iter().map(|&unit| Value::from(unit)).collect()),
        }
    }
}

impl From<&str> for PsString {
    fn from(value: &str) -> Self {
        PsString::from_utf8(value)
    }
}

impl From<String> for PsString {
    fn from(value: String) -> Self {
        PsString::from_utf8(&value)
    }
}

impl From<SmolStr> for PsString {
    fn from(value: SmolStr) -> Self {
        PsString::from_utf8(value.as_str())
    }
}

impl From<&SmolStr> for PsString {
    fn from(value: &SmolStr) -> Self {
        PsString::from_utf8(value.as_str())
    }
}
