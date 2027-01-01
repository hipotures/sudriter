//! Weighted triples of inner inverses. The third inverse is the binary
//! sum of the first two, so the relation holds by construction.
use crate::{TensorF2, ones, parity, rank, valid};
use anyhow::{Context, Result, ensure};

pub const MAX_ROWS: usize = 128;
pub const MAX_BYTES: usize = 2 + 8 * 4 + MAX_ROWS * (6 + 64 * 4);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Row {
    pub masks: [u8; 3],
    pub price: u16,
    pub g: Vec<u32>,
    pub h: Vec<u32>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub basis: Vec<u32>,
    pub rows: Vec<Row>,
}

pub fn oriented(t: &TensorF2, axis: usize) -> TensorF2 {
    t.permute([[0, 1, 2], [1, 0, 2], [2, 0, 1]][axis])
}

fn check_matrix(m: &[u32], g: &[u32]) -> bool {
    let apply = |r: u32, rows: &[u32]| ones(r).fold(0, |v, i| v ^ rows[i]);
    m.iter().all(|&row| apply(apply(row, g), m) == row)
}

impl Witness {
    fn shape(&self) -> Result<()> {
        ensure!(
            (3..=8).contains(&self.basis.len())
                && rank(self.basis.iter().copied()) == self.basis.len(),
            "inverse basis"
        );
        ensure!((1..=MAX_ROWS).contains(&self.rows.len()), "inverse rows");
        for row in &self.rows {
            ensure!(
                row.price != 0
                    && row.masks.iter().all(|&v| valid(v.into(), self.basis.len()))
                    && rank(row.masks.map(u32::from)) == 3,
                "inverse labels"
            );
            ensure!(
                (1..=32).contains(&row.g.len()) && row.h.len() == row.g.len(),
                "inverse shape"
            );
        }
        Ok(())
    }

    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        self.shape()?;
        let mut buf = vec![self.basis.len() as u8, self.rows.len() as u8];
        for u in &self.basis {
            buf.extend(u.to_le_bytes());
        }
        for row in &self.rows {
            buf.extend(row.masks);
            buf.extend(row.price.to_le_bytes());
            buf.push(row.g.len() as u8);
            for u in row.g.iter().chain(&row.h) {
                buf.extend(u.to_le_bytes());
            }
        }
        Ok(buf)
    }

    pub(crate) fn unpack(mut b: &[u8]) -> Result<Box<Self>> {
        fn take<const N: usize>(b: &mut &[u8]) -> Result<[u8; N]> {
            let (front, tail) = b.split_first_chunk().context("truncated inverse")?;
            *b = tail;
            Ok(*front)
        }
        fn vector(b: &mut &[u8], n: u8) -> Result<Vec<u32>> {
            (0..n).map(|_| Ok(u32::from_le_bytes(take(b)?))).collect()
        }
        let [n, count] = take(&mut b)?;
        ensure!(
            (3..=8).contains(&n) && (1..=MAX_ROWS).contains(&(count as usize)),
            "inverse lengths"
        );
        let basis = vector(&mut b, n)?;
        let mut rows = Vec::new();
        for _ in 0..count {
            let masks = take(&mut b)?;
            let price = u16::from_le_bytes(take(&mut b)?);
            let [width] = take(&mut b)?;
            ensure!((1..=32).contains(&width), "inverse width");
            rows.push(Row {
                masks,
                price,
                g: vector(&mut b, width)?,
                h: vector(&mut b, width)?,
            });
        }
        ensure!(b.is_empty(), "inverse trailing bytes");
        let w = Box::new(Self { basis, rows });
        w.shape()?;
        Ok(w)
    }

    /// The caller supplies the original, oriented tensor. Independent masks
    /// let the load loop cover every restriction of every possible factor.
    pub fn lower(&self, t: &TensorF2) -> Result<usize> {
        t.validate()?;
        self.shape()?;
        let [n, b, c] = t.dims;
        ensure!(
            self.basis.iter().all(|&u| valid(u, n)),
            "inverse mask range"
        );
        let mut load = vec![0u64; 1 << self.basis.len()];
        let mut demand = 0u64;
        for row in &self.rows {
            ensure!(
                row.g.len() == c
                    && row
                        .g
                        .iter()
                        .chain(&row.h)
                        .all(|&u| (u as u64) < (1u64 << b)),
                "inverse coordinates"
            );
            let sum: Vec<_> = row.g.iter().zip(&row.h).map(|(x, y)| x ^ y).collect();
            for (&x, g) in row.masks.iter().zip([&row.g, &row.h, &sum]) {
                let h = ones(x.into()).fold(0, |u, i| u ^ self.basis[i]);
                let m = t.contraction(0, h);
                ensure!(check_matrix(&m, g), "invalid inner inverse");
                demand += u64::from(row.price) * rank(m) as u64;
            }
            for (v, cost) in load.iter_mut().enumerate() {
                let seen = row
                    .masks
                    .map(|x| parity(x.into(), v as u32))
                    .iter()
                    .sum::<u32>();
                *cost += u64::from(row.price) * u64::from(seen.min(2));
            }
        }
        // At most 128 rows, three ranks <=32 and a 16-bit price per row.
        let peak = load.into_iter().max().unwrap_or(0);
        ensure!(peak > 0, "empty load");
        Ok(demand.div_ceil(peak) as usize)
    }
}

pub(crate) fn verify(t: &TensorF2, axis: usize, r: usize, w: &Witness) -> Result<()> {
    ensure!(
        w.lower(&oriented(t, axis))? > r,
        "no inverse triple contradiction"
    );
    Ok(())
}
