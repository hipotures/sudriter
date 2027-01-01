//! Exterior flattenings on three or five independent contractions.
//! The checker obtains the per-term rank by enumeration in local coordinates.
use crate::{TensorF2, factor_rank_coverage::flat, inverse_triple::oriented, rank, valid};
use anyhow::{Context, Result, ensure};
pub const MAX_BYTES: usize = 20;
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub masks: Vec<u32>,
}

impl Witness {
    fn shape(&self) -> Result<()> {
        ensure!(
            matches!(self.masks.len(), 3 | 5)
                && rank(self.masks.iter().copied()) == self.masks.len(),
            "invalid exterior basis"
        );
        Ok(())
    }
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        self.shape()?;
        Ok(self.masks.iter().flat_map(|x| x.to_le_bytes()).collect())
    }
    pub(crate) fn unpack(b: &[u8]) -> Result<Box<Self>> {
        ensure!(matches!(b.len(), 12 | 20), "exterior dimension");
        let w = Self {
            masks: b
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
            self.masks.iter().all(|&x| valid(x, t.dims[0])),
            "invalid exterior mask"
        );
        let n = self.masks.len();
        let p = n as u32 / 2;
        let layer = |w| (0..1u32 << n).filter(move |x| x.count_ones() == w);
        // In characteristic two there are no signs. For nested subsets
        // the unique new index determines the contraction in this block.
        let local: Vec<Vec<u32>> = layer(p)
            .map(|a| {
                layer(p + 1)
                    .map(|b| if a & b == a { b ^ a } else { 0 })
                    .collect()
            })
            .collect();
        let peak = (0u32..1 << n)
            .map(|v| {
                rank(local.iter().map(|row| {
                    row.iter()
                        .enumerate()
                        .fold(0u32, |z, (j, &h)| z | ((v & h).count_ones() << j))
                }))
            })
            .max()
            .context("missing local cost")?;
        ensure!(peak > 0, "empty exterior map");
        let phi: Vec<Vec<_>> = local
            .iter()
            .map(|row| {
                row.iter()
                    .map(|&x| {
                        if x == 0 {
                            0
                        } else {
                            self.masks[x.trailing_zeros() as usize]
                        }
                    })
                    .collect()
            })
            .collect();
        let f = flat(t, &phi).context("oversized exterior matrix")?;
        Ok(f.div_ceil(peak))
    }
}
pub(crate) fn verify(t: &TensorF2, a: usize, r: usize, w: &Witness) -> Result<()> {
    ensure!(w.lower(&oriented(t, a))? > r, "no exterior rank gap");
    Ok(())
}
