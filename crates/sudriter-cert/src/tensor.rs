use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
pub type Term = [u32; 3];
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(
    try_from = "crate::TensorInput<Vec<u32>>",
    into = "crate::TensorInput<Vec<u32>>"
)]
pub struct TensorF2 {
    pub dims: [usize; 3],
    pub bits: Vec<u32>,
}
pub fn ones(x: u32) -> impl Iterator<Item = usize> {
    std::iter::successors((x != 0).then_some(x), |n| {
        let v = n & (n - 1);
        (v != 0).then_some(v)
    })
    .map(|w| w.trailing_zeros() as usize)
}
pub fn insert(p: &mut [u32; 32], mut x: u32) -> bool {
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        if p[i] == 0 {
            p[i] = x;
            return true;
        }
        x ^= p[i]
    }
    false
}
pub fn rank(xs: impl IntoIterator<Item = u32>) -> usize {
    let mut p = [0; 32];
    xs.into_iter().filter(|&x| insert(&mut p, x)).count()
}
pub fn parity(x: u32, y: u32) -> u32 {
    (x & y).count_ones() & 1
}
pub fn valid(x: u32, n: usize) -> bool {
    x != 0 && u64::from(x) < (1u64 << n)
}
pub fn image(rows: &[u32], x: u32) -> u32 {
    rows.iter()
        .enumerate()
        .fold(0, |v, (i, &h)| v | (parity(h, x) << i))
}
pub fn quotient_map(n: usize, x: u32) -> Vec<u32> {
    let pivot = x.trailing_zeros() as usize;
    (0..n)
        .filter(|&i| i != pivot)
        .map(|i| (1 << i) | (((x >> i) & 1) << pivot))
        .collect()
}
impl TensorF2 {
    pub fn validate(&self) -> Result<()> {
        let [a, b, c] = self.dims;
        ensure!(
            self.dims.iter().all(|n| (1..=32).contains(n)),
            "dimensions must be in 1..=32"
        );
        ensure!(
            self.bits.len() == a * b && self.bits.iter().all(|v| u64::from(*v) < 1 << c),
            "malformed tensor"
        );
        Ok(())
    }
    pub fn zero(dims: [usize; 3]) -> Self {
        Self {
            dims,
            bits: vec![0; dims[0] * dims[1]],
        }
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
    pub fn add(&mut self, [x, y, z]: Term) {
        for i in ones(x) {
            for j in ones(y) {
                self.bits[i * self.dims[1] + j] ^= z
            }
        }
    }
    pub fn verified(&self, w: &[Term]) -> bool {
        let mut t = Self::zero(self.dims);
        for &v in w {
            if !(0..3).all(|i| valid(v[i], self.dims[i])) {
                return false;
            }
            t.add(v)
        }
        &t == self
    }
    pub fn permute(&self, order: [usize; 3]) -> Self {
        if order == [0, 1, 2] {
            return self.clone();
        }
        let mut t = Self::zero(order.map(|i| self.dims[i]));
        for term in self.terms() {
            t.add(order.map(|i| term[i]))
        }
        t
    }
    pub fn map(&self, axis: usize, rows: &[u32]) -> Self {
        let [a, b, _] = self.dims;
        let mut dims = self.dims;
        dims[axis] = rows.len();
        let mut t = Self::zero(dims);
        match axis {
            0 => {
                for (i, &h) in rows.iter().enumerate() {
                    for k in ones(h) {
                        for j in 0..b {
                            t.bits[i * b + j] ^= self.bits[k * b + j]
                        }
                    }
                }
            }
            1 => {
                for i in 0..a {
                    for (j, &h) in rows.iter().enumerate() {
                        for k in ones(h) {
                            t.bits[i * rows.len() + j] ^= self.bits[i * b + k]
                        }
                    }
                }
            }
            _ => {
                for (x, &v) in t.bits.iter_mut().zip(&self.bits) {
                    *x = image(rows, v)
                }
            }
        }
        t
    }
    pub fn quotient(&self, axis: usize, x: u32) -> Self {
        self.map(axis, &quotient_map(self.dims[axis], x))
    }
    pub fn contraction(&self, axis: usize, h: u32) -> Vec<u32> {
        if axis < 2 {
            self.map(axis, &[h]).bits
        } else {
            self.bits
                .chunks_exact(self.dims[1])
                .map(|row| {
                    row.iter()
                        .enumerate()
                        .fold(0, |v, (i, &x)| v | (parity(h, x) << i))
                })
                .collect()
        }
    }
    pub fn support(&self, axis: usize) -> Vec<u32> {
        let mut p = [0; 32];
        if axis == 2 {
            for &x in &self.bits {
                insert(&mut p, x);
            }
        } else {
            let mut rows = [0; 32];
            for j in 0..self.dims[1 - axis] {
                rows.fill(0);
                for i in 0..self.dims[axis] {
                    for k in ones(
                        self.bits[if axis == 0 {
                            i * self.dims[1] + j
                        } else {
                            j * self.dims[1] + i
                        }],
                    ) {
                        rows[k] |= 1 << i
                    }
                }
                for &x in &rows[..self.dims[2]] {
                    insert(&mut p, x);
                }
            }
        }
        p.into_iter().filter(|&x| x != 0).collect()
    }
    pub fn ranks(&self) -> [usize; 3] {
        std::array::from_fn(|i| self.support(i).len())
    }
    pub fn slices(&self) -> Vec<u128> {
        assert!(self.bits.len() <= 128);
        let mut s = vec![0; self.dims[2]];
        for (i, &v) in self.bits.iter().enumerate() {
            for k in ones(v) {
                s[k] |= 1u128 << i
            }
        }
        s
    }
}
