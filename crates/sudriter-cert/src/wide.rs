//! Coordinate words for large modes. A slice is an array of rows, not one word.
use crate::{FieldSpec, TensorF2, TensorInput};
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

pub type Term = [u128; 3];
pub type Maps = [Vec<u128>; 3];

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "TensorInput<Vec<u128>>", into = "TensorInput<Vec<u128>>")]
pub struct Tensor {
    pub dims: [usize; 3],
    pub bits: Vec<u128>,
}

impl TryFrom<TensorInput<Vec<u128>>> for Tensor {
    type Error = anyhow::Error;
    fn try_from(raw: TensorInput<Vec<u128>>) -> Result<Self> {
        raw.field.require_binary()?;
        let t = Self {
            dims: raw.dims,
            bits: raw.bits,
        };
        t.validate()?;
        Ok(t)
    }
}
impl From<Tensor> for TensorInput<Vec<u128>> {
    fn from(t: Tensor) -> Self {
        Self {
            field: FieldSpec::F2,
            dims: t.dims,
            bits: t.bits,
        }
    }
}
impl From<TensorF2> for Tensor {
    fn from(t: TensorF2) -> Self {
        Self {
            dims: t.dims,
            bits: t.bits.into_iter().map(u128::from).collect(),
        }
    }
}
pub fn ones(x: u128) -> impl Iterator<Item = usize> {
    std::iter::successors((x != 0).then_some(x), |n| {
        let v = n & (n - 1);
        (v != 0).then_some(v)
    })
    .map(|x| x.trailing_zeros() as usize)
}
pub fn image(rows: &[u128], v: u128) -> u128 {
    rows.iter().enumerate().fold(0, |acc, (i, &h)| {
        acc | (u128::from((v & h).count_ones() & 1) << i)
    })
}
pub fn valid(x: u128, n: usize) -> bool {
    x != 0 && x.ilog2() < n as u32
}
pub fn rank(rows: impl IntoIterator<Item = u128>) -> usize {
    let mut basis = [0u128; 128];
    let mut r = 0;
    for mut row in rows {
        while row != 0 {
            let slot = &mut basis[row.trailing_zeros() as usize];
            if *slot == 0 {
                *slot = row;
                r += 1;
                break;
            }
            row ^= *slot;
        }
    }
    r
}
impl Tensor {
    pub fn validate(&self) -> Result<()> {
        let [a, b, c] = self.dims;
        ensure!(
            (1..=128).contains(&a) && (1..=128).contains(&b) && (1..=128).contains(&c),
            "tensor {a}×{b}×{c} needs 1 to 128 coordinates on each axis"
        );
        ensure!(
            self.bits.len() == a * b && self.bits.iter().all(|&x| x == 0 || valid(x, c)),
            "malformed tensor"
        );
        Ok(())
    }
    pub fn narrow(&self) -> Option<TensorF2> {
        if self.dims.iter().any(|&n| n > 32) {
            return None;
        }
        Some(TensorF2 {
            dims: self.dims,
            bits: self
                .bits
                .iter()
                .map(|&x| u32::try_from(x).ok())
                .collect::<Option<_>>()?,
        })
    }
    pub fn terms(&self) -> Vec<Term> {
        let b = self.dims[1];
        self.bits
            .iter()
            .enumerate()
            .filter(|&(_, &v)| v != 0)
            .map(|(i, &v)| [1 << (i / b), 1 << (i % b), v])
            .collect()
    }
    pub fn verified(&self, w: &[Term]) -> bool {
        if self.validate().is_err() {
            return false;
        }
        let mut words = vec![0u128; self.bits.len()];
        for &[x, y, z] in w {
            if ![x, y, z]
                .into_iter()
                .zip(self.dims)
                .all(|(v, n)| valid(v, n))
            {
                return false;
            }
            for i in ones(x) {
                for j in ones(y) {
                    words[i * self.dims[1] + j] ^= z;
                }
            }
        }
        words == self.bits
    }
    pub fn flatten(&self, axis: usize) -> usize {
        if axis == 2 {
            return rank(self.bits.iter().copied());
        }
        let [_, b, c] = self.dims;
        let mut rows = vec![0u128; self.dims[1 - axis] * c];
        for (index, &v) in self.bits.iter().enumerate() {
            let pair = [index / b, index % b];
            for k in ones(v) {
                rows[pair[1 - axis] * c + k] |= 1 << pair[axis]
            }
        }
        rank(rows)
    }
    pub fn ranks(&self) -> [usize; 3] {
        std::array::from_fn(|axis| self.flatten(axis))
    }
    pub fn map(&self, axis: usize, rows: &[u128]) -> Self {
        let [a, b, _] = self.dims;
        let mut dims = self.dims;
        dims[axis] = rows.len();
        let mut bits = vec![0; dims[0] * dims[1]];
        match axis {
            0 => {
                for (i, &h) in rows.iter().enumerate() {
                    for k in ones(h) {
                        for j in 0..b {
                            bits[i * b + j] ^= self.bits[k * b + j]
                        }
                    }
                }
            }
            1 => {
                for i in 0..a {
                    for (j, &h) in rows.iter().enumerate() {
                        for k in ones(h) {
                            bits[i * rows.len() + j] ^= self.bits[i * b + k]
                        }
                    }
                }
            }
            _ => {
                for (out, &v) in bits.iter_mut().zip(&self.bits) {
                    *out = image(rows, v)
                }
            }
        }
        Self { dims, bits }
    }
    pub fn contraction(&self, axis: usize, h: u128) -> Vec<u128> {
        if axis != 2 {
            return self.map(axis, &[h]).bits;
        }
        self.bits
            .chunks_exact(self.dims[1])
            .map(|row| {
                row.iter().enumerate().fold(0, |v, (i, x)| {
                    v | (u128::from((h & x).count_ones() & 1) << i)
                })
            })
            .collect()
    }
    pub fn quotient(&self, axis: usize, x: u128) -> Self {
        let p = x.trailing_zeros() as usize;
        let map = (0..self.dims[axis])
            .filter(|&i| i != p)
            .map(|i| (1 << i) | (((x >> i) & 1) << p))
            .collect::<Vec<_>>();
        self.map(axis, &map)
    }
}

// Reconstruct all output bits at once. This second check traverses input
// coordinates rather than iterating the set bits of the factors.
pub fn check_entries(t: &Tensor, terms: &[Term]) -> bool {
    if !t.verified(terms) {
        return false;
    }
    let [a, b, _] = t.dims;
    (0..a).all(|i| {
        let mut row = [0u128; 128];
        for &[x, y, z] in terms {
            if x >> i & 1 != 0 {
                for (j, v) in row[..b].iter_mut().enumerate() {
                    if y >> j & 1 != 0 {
                        *v ^= z;
                    }
                }
            }
        }
        row[..b] == t.bits[i * b..(i + 1) * b]
    })
}

pub fn verify(t: &Tensor, r: usize, p: &crate::Step) -> Result<()> {
    t.validate()?;
    ensure!(r < t.bits.len(), "coordinate upper bound");
    match p {
        crate::Step::Flat(a) if *a < 3 => ensure!(t.flatten(*a as usize) > r, "flattening"),
        crate::Step::SubspaceDual(a, rows) if *a < 3 => {
            let axis = *a as usize;
            let n = rows.len();
            ensure!(
                (1..=8).contains(&n)
                    && rows.iter().all(|&h| valid(h, t.dims[axis]))
                    && rank(rows.iter().copied()) == n,
                "invalid dual basis"
            );
            // Each term is seen by either zero or exactly half the masks.
            // Recompute only the indicated subspace, without selecting a new one.
            let mut total = 0usize;
            for x in 1..1usize << n {
                let h = ones(x as u128).fold(0, |v, i| v ^ rows[i]);
                total += rank(t.contraction(axis, h));
            }
            ensure!(total > r * (1 << (n - 1)), "insufficient capacity");
        }
        _ => anyhow::bail!("unsupported wide proof step"),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn small_path_parity_and_full_width() {
        let small = TensorF2 {
            dims: [3, 2, 4],
            bits: vec![4, 7, 0, 13, 6, 9],
        };
        let w: Tensor = small.clone().into();
        assert_eq!(w.narrow().as_ref(), Some(&small));
        assert_eq!(w.ranks(), small.ranks());
        for a in 0..3 {
            for h in 1..1 << small.dims[a] {
                assert_eq!(
                    w.quotient(a, h).narrow().unwrap(),
                    small.quotient(a, h as u32)
                );
                assert_eq!(
                    w.contraction(a, h),
                    small
                        .contraction(a, h as u32)
                        .into_iter()
                        .map(u128::from)
                        .collect::<Vec<_>>()
                );
            }
        }
        let mut t = Tensor {
            dims: [128; 3],
            bits: vec![0; 128 * 128],
        };
        t.bits[128 * 128 - 1] = 1 << 127;
        assert!(check_entries(&t, &[[1 << 127; 3]]));
        assert_eq!(t.ranks(), [1; 3]);
        assert_eq!(t.quotient(2, 1 << 127).ranks(), [0; 3]);
        let raw = serde_json::to_vec(&t).unwrap();
        assert_eq!(serde_json::from_slice::<Tensor>(&raw).unwrap(), t);
        let invalid = crate::Step::SubspaceDual(0, vec![1, 1]);
        assert!(verify(&t, 0, &invalid).is_err());
    }
}
