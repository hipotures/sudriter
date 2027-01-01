//! Two levels of integer rounding, compressed as the choice of a
//! contraction basis and a depth. All incidence and rank data are rebuilt.
use crate::{TensorF2, inverse_triple::oriented, ones, rank, valid};
use anyhow::{Result, ensure};
pub const MAX_BYTES: usize = 29;
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub rounds: u8,
    pub basis: Vec<u32>,
}

fn lines(n: usize) -> Vec<[usize; 3]> {
    let mut rows = vec![];
    for a in 1..n {
        for b in 1..a {
            if a ^ b < b {
                rows.push([a, b, a ^ b]);
            }
        }
    }
    rows
}
fn sees<const N: usize>(v: usize, row: &[usize; N]) -> bool {
    row.iter().any(|&u| (u & v).count_ones() % 2 != 0)
}

// For any local evaluation on the independent generators, at most
// 'divisor' children see it. Checking all evaluations includes the zero one.
fn divisor<const N: usize>(n: usize, rows: &[[usize; N]]) -> usize {
    (0..n)
        .map(|v| rows.iter().filter(|row| sees(v, row)).count())
        .max()
        .unwrap_or(0)
}

impl Witness {
    fn shape(&self) -> Result<()> {
        ensure!(
            (1..=2).contains(&self.rounds)
                && (self.rounds as usize + 1..=7).contains(&self.basis.len())
                && rank(self.basis.iter().copied()) == self.basis.len(),
            "invalid rounding basis"
        );
        Ok(())
    }
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        self.shape()?;
        let mut b = vec![self.rounds];
        b.extend(self.basis.iter().flat_map(|x| x.to_le_bytes()));
        Ok(b)
    }
    pub(crate) fn unpack(b: &[u8]) -> Result<Box<Self>> {
        ensure!(
            (9..=MAX_BYTES).contains(&b.len()) && b.len() % 4 == 1,
            "integer cut frame"
        );
        let w = Self {
            rounds: b[0],
            basis: b[1..]
                .as_chunks::<4>()
                .0
                .iter()
                .map(|&x| u32::from_le_bytes(x))
                .collect(),
        };
        w.shape()?;
        Ok(Box::new(w))
    }
    pub fn lower(&self, t: &TensorF2) -> Result<usize> {
        t.validate()?;
        self.shape()?;
        ensure!(
            self.basis.iter().all(|&x| valid(x, t.dims[0])),
            "invalid cut mask"
        );
        let u = 1usize << self.basis.len();
        let d: Vec<_> = (0..u)
            .map(|x| {
                let h = ones(x as u32).fold(0, |v, i| v ^ self.basis[i]);
                rank(t.contraction(0, h))
            })
            .collect();

        let first = divisor(4, &[[1], [2], [3]]);
        let inside = lines(8);
        let second = divisor(8, &inside);
        ensure!(first > 0 && second > 0, "empty rounding step");
        let line = |a: usize, b: usize| (d[a] + d[b] + d[a ^ b]).div_ceil(first);
        let mut total = 0usize;
        let mut loads = vec![0usize; u];
        let mut add = |value: usize, basis: [usize; 3]| {
            total += value;
            for (v, c) in loads.iter_mut().enumerate() {
                *c += usize::from(sees(v, &basis));
            }
        };
        if self.rounds == 1 {
            for [a, b, c] in lines(u) {
                add(line(a, b), [a, b, c]);
            }
        } else {
            // Use the least nonzero vector, the least vector off its
            // span, then the least vector off the resulting line.
            for x in 1..u {
                for y in x + 1..u {
                    if y ^ x < y {
                        continue;
                    }
                    for z in y + 1..u {
                        if z ^ x < z || z ^ y < z || z ^ x ^ y < z {
                            continue;
                        }
                        let h = [0, x, y, x ^ y, z, x ^ z, y ^ z, x ^ y ^ z];
                        let sum: usize = inside.iter().map(|&[a, b, _]| line(h[a], h[b])).sum();
                        add(sum.div_ceil(second), [x, y, z]);
                    }
                }
            }
        }
        let peak = loads.into_iter().max().unwrap_or(0);
        ensure!(peak > 0, "no active charge");
        Ok(total.div_ceil(peak))
    }
}
pub(crate) fn verify(t: &TensorF2, a: usize, r: usize, w: &Witness) -> Result<()> {
    ensure!(w.lower(&oriented(t, a))? > r, "no rounded gap");
    Ok(())
}
