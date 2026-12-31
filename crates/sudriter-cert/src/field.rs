//! Boundary types. Arithmetic backends have disjoint representations.
use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::str::FromStr;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum FieldSpec {
    F2,
    Fp(u32),
    Fq { p: u32, k: u32 },
}
impl FromStr for FieldSpec {
    type Err = anyhow::Error;
    fn from_str(s: &str) -> Result<Self> {
        match s.split(':').collect::<Vec<_>>().as_slice() {
            ["f2"] => Ok(Self::F2),
            ["fp", p] => Ok(Self::Fp(p.parse()?)),
            ["fq", p, k] => Ok(Self::Fq {
                p: p.parse()?,
                k: k.parse()?,
            }),
            _ => bail!("expected f2, fp:P or fq:P:K"),
        }
    }
}
impl FieldSpec {
    pub fn require_binary(self) -> Result<()> {
        ensure!(
            self == Self::F2,
            "unsupported field {self:?}, only f2 arithmetic is enabled"
        );
        Ok(())
    }
    // One byte for the field family. Future prime and extension fields
    // must append their parameters before the instance digest.
    pub const fn tag(self) -> u8 {
        match self {
            Self::F2 => 1,
            Self::Fp(_) => 2,
            Self::Fq { .. } => 3,
        }
    }
}
#[derive(Serialize, Deserialize)]
pub struct TensorInput<B> {
    pub field: FieldSpec,
    pub dims: [usize; 3],
    pub bits: B,
}

impl TryFrom<TensorInput<Vec<u32>>> for crate::TensorF2 {
    type Error = anyhow::Error;
    fn try_from(raw: TensorInput<Vec<u32>>) -> Result<Self> {
        raw.field.require_binary()?;
        let t = Self {
            dims: raw.dims,
            bits: raw.bits,
        };
        t.validate()?;
        Ok(t)
    }
}
impl From<crate::TensorF2> for TensorInput<Vec<u32>> {
    fn from(t: crate::TensorF2) -> Self {
        Self {
            field: FieldSpec::F2,
            dims: t.dims,
            bits: t.bits,
        }
    }
}
