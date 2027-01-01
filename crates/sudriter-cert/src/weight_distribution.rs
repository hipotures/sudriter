//! Exact integer radial dual on the full weight interval.
//! The checker knows neither the optimization method nor its tolerances.
use crate::{TensorF2, rank};
use anyhow::{Result, ensure};
pub const MAX_CAP: usize = 40;
pub const MAX_BYTES: usize = 8 * (MAX_CAP + 1);
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub score: Vec<i64>,
}

fn choose(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    (1..=k.min(n - k)).fold(1, |v, i| v * (n + 1 - i) as i128 / i as i128)
}
fn poly(r: usize, w: usize, i: usize) -> i128 {
    (0..=i.min(w))
        .map(|k| (-1i128).pow(k as u32) * choose(w, k) * choose(r - w, i - k))
        .sum()
}

impl Witness {
    fn shape(&self) -> Result<()> {
        ensure!(
            (2..=MAX_CAP + 1).contains(&self.score.len())
                && self.score.iter().all(|v| v.unsigned_abs() <= 1u64 << 56),
            "radial coefficients"
        );
        Ok(())
    }
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        self.shape()?;
        Ok(self.score.iter().flat_map(|x| x.to_le_bytes()).collect())
    }
    pub(crate) fn unpack(b: &[u8]) -> Result<Box<Self>> {
        ensure!(b.len() <= MAX_BYTES && b.len() % 8 == 0, "radial frame");
        let w = Self {
            score: b
                .as_chunks::<8>()
                .0
                .iter()
                .map(|&x| i64::from_le_bytes(x))
                .collect(),
        };
        w.shape()?;
        Ok(Box::new(w))
    }
    pub fn check(&self, hist: &[usize]) -> Result<()> {
        self.shape()?;
        let r = self.score.len() - 1;
        ensure!(
            hist.len() == r + 1 && hist[0] == 0 && hist.iter().all(|&x| x < 65536),
            "nonconcise or malformed census"
        );
        // Even a full transform has absolute value at most 2^(56+40).
        let mut upper = i128::from(self.score[0]);
        let mut high = i64::MIN;
        for j in (1..=r).rev() {
            high = high.max(self.score[j]);
            upper += hist[j] as i128 * i128::from(high);
        }
        ensure!(upper < 0, "radial upper bound");
        for j in 0..=r {
            let transform = (0..=r)
                .map(|i| poly(r, j, i) * i128::from(self.score[i]))
                .sum::<i128>();
            ensure!(transform >= 0, "negative radial transform");
        }
        Ok(())
    }
}
pub(crate) fn verify(t: &TensorF2, a: usize, r: usize, w: &Witness) -> Result<()> {
    let n = t.dims[a];
    ensure!(
        n <= 16 && (1..=MAX_CAP).contains(&r) && w.score.len() == r + 1,
        "radial domain"
    );
    let mut hist = vec![0; r + 1];
    for h in 1..1 << n {
        let d = rank(t.contraction(a, h));
        ensure!((1..=r).contains(&d), "invalid contraction rank");
        hist[d] += 1;
    }
    w.check(&hist)
}
