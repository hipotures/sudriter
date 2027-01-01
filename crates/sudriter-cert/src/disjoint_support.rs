//! If a side has tight support, projecting that support out leaves
//! only terms disjoint from the activation word. Sylvester's inequality
//! charges one extra active term per side that cannot be tight.
use crate::{Step, TensorF2, inverse_triple::oriented, ones, parity, rank};
use anyhow::{Result, ensure};

pub const MAX_BYTES: usize = 2 * ((1 << 10) - 1);
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub outside: Vec<[u8; 2]>,
}

/// Select up to six independent annihilators. A smaller section is valid.
pub fn restriction(t: &TensorF2, m: &[u32], side: usize) -> Option<TensorF2> {
    let n = t.dims[side];
    let mut pivot = [0; 32];
    if side == 1 {
        for j in 0..t.dims[2] {
            crate::insert(
                &mut pivot,
                m.iter()
                    .enumerate()
                    .fold(0, |v, (i, x)| v | (((x >> j) & 1) << i)),
            );
        }
    } else {
        for &v in m {
            crate::insert(&mut pivot, v);
        }
    }
    let rows: Vec<_> = (0..n)
        .filter(|&i| pivot[i] == 0)
        .map(|i| {
            let mut v = 1 << i;
            for j in (0..n).rev() {
                v |= parity(pivot[j], v) << j;
            }
            v
        })
        .take(6)
        .collect();
    if rows.is_empty() {
        return None;
    }
    // Explicitly check vanishing on every generator of the support.
    let killed = rows.iter().all(|&h| {
        if side == 1 {
            ones(h).fold(0, |x, i| x ^ m[i]) == 0
        } else {
            m.iter().all(|&x| parity(x, h) == 0)
        }
    });
    killed.then(|| t.map(side, &rows))
}

fn outside(t: &TensorF2, m: &[u32], side: usize, l: u8) -> Result<()> {
    if l == 0 {
        return Ok(());
    }
    let Some(q) = restriction(t, m, side) else {
        anyhow::bail!("no disjoint section")
    };
    let cap = usize::from(l) - 1;
    let proof = if let Some(a) = q.ranks().iter().position(|&x| x > cap) {
        Step::Flat(a as u8)
    } else {
        Step::Dual(side as u8, (1..1 << q.dims[side]).map(|h| (h, 1)).collect())
    };
    crate::verify(&q, cap, &proof)
}

impl Witness {
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        ensure!(
            !self.outside.is_empty() && self.outside.len() <= MAX_BYTES / 2,
            "invalid section count"
        );
        Ok(self.outside.as_flattened().to_vec())
    }
    pub(crate) fn unpack(b: &[u8]) -> Result<Box<Self>> {
        ensure!(
            !b.is_empty() && b.len() <= MAX_BYTES && b.len() % 2 == 0,
            "invalid section frame"
        );
        Ok(Box::new(Self {
            outside: b.as_chunks::<2>().0.to_vec(),
        }))
    }

    pub fn weights(&self, t: &TensorF2, r: usize) -> Result<Vec<usize>> {
        t.validate()?;
        let n = t.dims[0];
        ensure!(
            n <= 10 && self.outside.len() == (1usize << n) - 1 && r <= 1024,
            "section census"
        );
        let mut weights = Vec::with_capacity(self.outside.len());
        for (i, &[b, c]) in self.outside.iter().enumerate() {
            let m = t.contraction(0, i as u32 + 1);
            let d = rank(m.iter().copied());
            outside(t, &m, 1, b)?;
            outside(t, &m, 2, c)?;
            // Each summand is monotone. The first admissible value cannot
            // exceed d+2. Above r the local claim holds vacuously.
            let v = (d..=d + 2).find(|&w| {
                d + usize::from(w + usize::from(b) > r) + usize::from(w + usize::from(c) > r) <= w
            });
            weights.push(v.unwrap_or(d + 2));
        }
        Ok(weights)
    }
}

pub(crate) fn verify(t: &TensorF2, a: usize, r: usize, w: &Witness) -> Result<()> {
    let t = oriented(t, a);
    let weights = w.weights(&t, r)?;
    // Every nonzero vector is seen by exactly half the masks.
    let peak = 1usize << (t.dims[0] - 1);
    ensure!(
        r * peak < weights.iter().sum::<usize>(),
        "no disjoint support gap"
    );
    Ok(())
}
