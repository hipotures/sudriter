//! Coverage via one checked restriction and verified changes of coordinates.
//! No classification of matrix orbits is assumed. The finite family is the
//! specified walk through actual tensor symmetries, including repetitions.
use crate::{Step, TensorF2, insert, inverse_triple::oriented, ones, parity, rank, valid};
use anyhow::{Context, Result, ensure};
pub const MAX_BYTES: usize = 32_768;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub phi: Vec<Vec<u32>>,
    pub basis: Vec<u32>,
    pub actions: Vec<[Vec<u32>; 3]>,
    pub count: usize,
    pub lower: usize,
    pub child: Step,
}

fn vector(b: &mut &[u8]) -> Result<Vec<u32>> {
    let (n, tail) = b.split_first().context("missing map size")?;
    ensure!((1..=32).contains(n), "bad map size");
    *b = tail;
    (0..*n)
        .map(|_| {
            let (x, tail) = b.split_first_chunk().context("truncated map")?;
            *b = tail;
            Ok(u32::from_le_bytes(*x))
        })
        .collect()
}

impl Witness {
    fn shape(&self) -> Result<()> {
        ensure!(
            (1..=1024).contains(&self.count) && (1..=1024).contains(&self.lower),
            "coverage range"
        );
        ensure!(
            (1..=64).contains(&self.actions.len()) && (1..=8).contains(&self.phi.len()),
            "coverage sizes"
        );
        ensure!(
            (1..=8).contains(&self.basis.len())
                && rank(self.basis.iter().copied()) == self.basis.len(),
            "coverage basis"
        );
        ensure!(
            (1..=8).contains(&self.phi[0].len())
                && self.phi.iter().all(|v| v.len() == self.phi[0].len()),
            "coverage block"
        );
        ensure!(
            matches!(
                self.child,
                Step::InverseTriple(..) | Step::Flat(_) | Step::SubspaceDual(..) | Step::Dual(..)
            ),
            "unsupported coverage premise"
        );
        Ok(())
    }
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        self.shape()?;
        let mut b = vec![self.phi.len() as u8, self.actions.len() as u8];
        b.extend((self.count as u16).to_le_bytes());
        b.extend((self.lower as u16).to_le_bytes());
        for v in std::iter::once(&self.basis)
            .chain(&self.phi)
            .chain(self.actions.iter().flatten())
        {
            ensure!((1..=32).contains(&v.len()), "map width");
            b.push(v.len() as u8);
            for u in v {
                b.extend(u.to_le_bytes());
            }
        }
        Ok(b)
    }
    pub(crate) fn unpack(b: &[u8], child: Step) -> Result<Box<Self>> {
        let (&[rows, n, i, j, k, l], mut b) =
            b.split_first_chunk().context("missing coverage data")?;
        ensure!(rows <= 8 && n <= 64, "oversized coverage");
        let w = Self {
            count: u16::from_le_bytes([i, j]).into(),
            lower: u16::from_le_bytes([k, l]).into(),
            basis: vector(&mut b)?,
            phi: (0..rows).map(|_| vector(&mut b)).collect::<Result<_>>()?,
            actions: (0..n)
                .map(|_| Ok([vector(&mut b)?, vector(&mut b)?, vector(&mut b)?]))
                .collect::<Result<_>>()?,
            child,
        };
        ensure!(b.is_empty(), "trailing coverage");
        w.shape()?;
        Ok(Box::new(w))
    }
}

// Rows are indexed by (block row, matrix row), columns by the analogous pair.
pub fn flat(t: &TensorF2, phi: &[Vec<u32>]) -> Option<usize> {
    let [n, b, c] = t.dims;
    let width = phi.first()?.len();
    if width == 0 || width * c > 128 || phi.len() * b > 128 {
        return None;
    }
    let mut full = vec![0u128; phi.len() * b];
    for (i, u) in phi.iter().enumerate() {
        if u.len() != width {
            return None;
        }
        for (j, &h) in u.iter().enumerate() {
            if u64::from(h) >= 1u64 << n {
                return None;
            }
            for (p, v) in t.contraction(0, h).into_iter().enumerate() {
                full[i * b + p] |= (v as u128) << (j * c);
            }
        }
    }
    Some(crate::wide::rank(full))
}
fn kernel(rows: &[u32], n: usize) -> Vec<u32> {
    let mut pivots = [0; 32];
    for &x in rows {
        insert(&mut pivots, x);
    }
    (0..n)
        .filter(|&i| pivots[i] == 0)
        .map(|i| {
            let mut x = 1 << i;
            for j in (0..n).rev() {
                x |= parity(pivots[j], x) << j;
            }
            x
        })
        .collect()
}

fn stable(t: &TensorF2, action: &[Vec<u32>; 3]) -> bool {
    let mut transformed = t.clone();
    for (i, m) in action.iter().enumerate() {
        if m.len() != t.dims[i]
            || m.iter().any(|&u| !valid(u, m.len()))
            || rank(m.iter().copied()) != m.len()
        {
            return false;
        }
        transformed = transformed.map(i, m);
    }
    transformed == *t
}

pub fn check(t: &TensorF2, r: usize, w: &Witness, stop: &dyn Fn() -> bool) -> Result<()> {
    t.validate()?;
    w.shape()?;
    let n = t.dims[0];
    ensure!(
        n <= 25 && r <= 1024 && w.lower <= r && (n <= 16 || w.lower == r),
        "coverage domain"
    );
    ensure!(w.basis.iter().all(|&u| valid(u, n)), "coverage coordinates");
    let f = flat(t, &w.phi).context("invalid linear map")?;
    ensure!(f > r, "weak block rank");
    crate::verify(&t.map(0, &w.basis), w.lower - 1, &w.child)?;
    for g in &w.actions {
        ensure!(!stop() && stable(t, g), "unverified tensor symmetry");
    }
    // A group element sends every decomposition to one of the same length.
    // Compose the first-factor maps on the right, tracking just the masks.
    let mut rows = w.basis.clone();
    let mut state = 1u32;
    let mut hits = vec![0u16; if r == w.lower { 0 } else { 1 << n }];
    let mut covered = vec![0u64; (1usize << n).div_ceil(64)];
    ensure!(
        w.count * (1usize << (n - rows.len())) <= 1 << 30,
        "coverage work"
    );
    for _ in 0..w.count {
        if stop() {
            anyhow::bail!("cancelled");
        }
        let k = kernel(&rows, n);
        let mut v = 0;
        for z in 1usize..(1 << k.len()) {
            v ^= k[z.trailing_zeros() as usize] as usize;
            if z.is_multiple_of(65536) && stop() {
                anyhow::bail!("cancelled");
            }
            if w.lower == r {
                covered[v / 64] |= 1u64 << (v % 64);
            } else {
                hits[v] += 1;
            }
        }
        for _ in 0..n {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            let a = &w.actions[state as usize % w.actions.len()][0];
            for x in &mut rows {
                *x = ones(*x).fold(0, |v, i| v ^ a[i]);
            }
        }
    }
    // Each nonzero cost above one bounds a/b by killed/(cost-1).
    // For L=r the bitset already proves a/b=1/7 for covered vectors
    // because every block has rank at most eight.
    let (mut a, mut b) = if w.lower == r {
        (1, 7)
    } else {
        (w.count * (r - w.lower) + 1, 1)
    };
    for (block, &seen) in covered.iter().enumerate() {
        if block % 256 == 0 && stop() {
            anyhow::bail!("cancelled");
        }
        let mut bits = !seen;
        while bits != 0 {
            let u = block * 64 + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if u == 0 || u >= 1 << n {
                continue;
            }
            let cost = rank(w.phi.iter().map(|row| crate::image(row, u as u32)));
            if cost > 1 {
                ensure!(r > w.lower, "uncovered high-rank factor");
                let killed = usize::from(hits[u]);
                if a * (cost - 1) > b * killed {
                    (a, b) = (killed, cost - 1);
                }
                ensure!(
                    a * (f - r) > b * w.count * (r - w.lower),
                    "insufficient factor coverage"
                );
            }
        }
    }
    let peak = a + b * w.count;
    ensure!(
        r * peak < a * f + b * w.count * w.lower,
        "no coverage contradiction"
    );
    Ok(())
}

pub(crate) fn verify(t: &TensorF2, a: usize, r: usize, w: &Witness) -> Result<()> {
    check(&oriented(t, a), r, w, &|| false)
}
