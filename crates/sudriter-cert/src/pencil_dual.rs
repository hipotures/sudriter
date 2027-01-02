//! Zero-trust verifier and wire codec for `PencilDual` (SDT v2 opcode 35).
//!
//! Certifies a positive-integer weighted linear dual over universal F2 tensor
//! cuts on a chosen mode `axis` (dimension `d_a <= MAX_AXIS_DIM`):
//! - `Contraction`: single slice `M(h)`, load `1[h.x = 1]`, demand `rk(M(h))`.
//! - `Pencil`: 2-slice matrix pencil `(u0, u1)` with checked `L M(u0) R = I_n`
//!   and `X = L M(u1) R`, load `1[u0.x = 1 || u1.x = 1]`, demand
//!   `n + max(rk(X) - rk(X^2), rk(X + I) - rk((X + I)^2), ceil(rk(X^2 + X) / 2))`.
//! - `Block`: general `p x q` block/Koszul flattening `phi`, load `rk([phi_ij.x])`,
//!   demand `rk(block_flat(T, phi))`.
//! - `Inverse`: triple of inner inverses `(h0, h1, h2)` with checked
//!   `M(h_k) G_k M(h_k) = M(h_k)` and `G_0 + G_1 + G_2 = 0`, load
//!   `min(2, sum_k 1[h_k.x = 1])`, demand `sum_k rk(M(h_k))`.
//!
//! Soundness: if `sum_j w_j D_j > r * max_{x != 0} sum_j w_j load_j(x)`, no
//! rank-`r` decomposition exists over F2. All accumulation uses `u128` with
//! checked arithmetic.
use crate::{TensorF2, inverse_triple::oriented, ones, parity, rank, valid};
use anyhow::{Context, Result, bail, ensure};

pub const MAX_BYTES: usize = 65_536;
pub const MAX_CUTS: usize = 512;
pub const MAX_AXIS_DIM: usize = 12;
pub const MAX_PENCIL_DIM: usize = 32;
pub const MAX_BLOCK_DIM: usize = 16;
pub const MAX_BLOCK_SIZE: usize = 512;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Cut {
    Contraction {
        h: u32,
    },
    Pencil {
        u0: u32,
        u1: u32,
        /// `n` row masks in `F2^b` (`L[i]` encodes row `i` of `L`).
        l: Vec<u32>,
        /// `n` column masks in `F2^c` (`R[k]` encodes column `k` of `R`).
        r: Vec<u32>,
    },
    Block {
        p: u8,
        q: u8,
        /// Row-major `p * q` contraction masks on `axis` (0 denotes zero block).
        phi: Vec<u32>,
    },
    Inverse {
        h: [u32; 3],
        /// Inner inverses `G_k`, each of length `c` with entries in `F2^b`.
        g: [Vec<u32>; 3],
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightedCut {
    pub weight: u32,
    pub cut: Cut,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub cuts: Vec<WeightedCut>,
}

fn check_shape(w: &Witness) -> Result<()> {
    ensure!(
        !w.cuts.is_empty() && w.cuts.len() <= MAX_CUTS,
        "pencil dual cut count"
    );
    for wc in &w.cuts {
        ensure!(wc.weight > 0, "pencil dual zero weight");
        match &wc.cut {
            Cut::Contraction { .. } => {}
            Cut::Pencil { u0, u1, l, r } => {
                ensure!(u0 != u1, "pencil dual identical masks");
                let n = l.len();
                ensure!(
                    (1..=MAX_PENCIL_DIM).contains(&n) && r.len() == n,
                    "pencil dual matrix size"
                );
            }
            Cut::Block { p, q, phi } => {
                let (p, q) = (*p as usize, *q as usize);
                ensure!(
                    (1..=MAX_BLOCK_DIM).contains(&p)
                        && (1..=MAX_BLOCK_DIM).contains(&q)
                        && phi.len() == p * q,
                    "pencil dual block shape"
                );
            }
            Cut::Inverse { g, .. } => {
                let width = g[0].len();
                ensure!(
                    (1..=MAX_PENCIL_DIM).contains(&width) && g.iter().all(|v| v.len() == width),
                    "pencil dual inverse width"
                );
            }
        }
    }
    Ok(())
}

/// Multiply `L (n x b) * M (b x c) * R (c x n)` over F2, returning `n` row masks in `F2^n`.
fn mul_lmr(l: &[u32], m: &[u32], r: &[u32]) -> Vec<u32> {
    let n = l.len();
    let mut out = vec![0u32; n];
    for (i, &lrow) in l.iter().enumerate() {
        let mut lm = 0u32;
        for j in ones(lrow) {
            lm ^= m[j];
        }
        let mut row = 0u32;
        for (k, &rcol) in r.iter().enumerate() {
            row |= parity(lm, rcol) << k;
        }
        out[i] = row;
    }
    out
}

/// Multiply square binary matrix `A (n x n)` by itself, stored as row masks.
fn sq_mat_mul_self(a: &[u32]) -> Vec<u32> {
    a.iter()
        .map(|&row| ones(row).fold(0u32, |acc, k| acc ^ a[k]))
        .collect()
}

/// Exact idempotent pencil rank lower bound `D_pencil(n, X)` over F2.
pub fn pencil_demand(x: &[u32]) -> usize {
    let n = x.len();
    let x2 = sq_mat_mul_self(x);
    let x_plus_i: Vec<u32> = x
        .iter()
        .enumerate()
        .map(|(i, &row)| row ^ (1u32 << i))
        .collect();
    // Over F2, (X + I)^2 = X^2 + I.
    let x_plus_i_2: Vec<u32> = x2
        .iter()
        .enumerate()
        .map(|(i, &row)| row ^ (1u32 << i))
        .collect();
    let x2_plus_x: Vec<u32> = x2.iter().zip(x).map(|(&a, &b)| a ^ b).collect();
    let b0 = rank(x.iter().copied()).saturating_sub(rank(x2.iter().copied()));
    let b1 = rank(x_plus_i.iter().copied()).saturating_sub(rank(x_plus_i_2.iter().copied()));
    let b2 = rank(x2_plus_x.iter().copied()).div_ceil(2);
    n + b0.max(b1).max(b2)
}

/// Rank of a binary matrix with up to 512 columns (`[u64; 8]` per row).
fn rank_512(rows: Vec<[u64; 8]>) -> usize {
    let mut pivots: [[u64; 8]; MAX_BLOCK_SIZE] = [[0u64; 8]; MAX_BLOCK_SIZE];
    let mut rk = 0usize;
    for mut row in rows {
        let mut word = 0usize;
        while word < 8 {
            if row[word] == 0 {
                word += 1;
                continue;
            }
            let bit = row[word].trailing_zeros() as usize;
            let col = word * 64 + bit;
            if pivots[col][word] == 0 {
                pivots[col] = row;
                rk += 1;
                break;
            }
            for w in word..8 {
                row[w] ^= pivots[col][w];
            }
        }
    }
    rk
}

/// Flattening rank of a `p x q` block matrix over an oriented tensor `t` (`p*b, q*c <= 512`).
pub fn block_flat_rank(t: &TensorF2, p: usize, q: usize, phi: &[u32]) -> Result<usize> {
    let [n, b, c] = t.dims;
    ensure!(
        (1..=MAX_BLOCK_DIM).contains(&p)
            && (1..=MAX_BLOCK_DIM).contains(&q)
            && phi.len() == p * q
            && p * b <= MAX_BLOCK_SIZE
            && q * c <= MAX_BLOCK_SIZE,
        "pencil dual block dimensions"
    );
    let mut mat = vec![[0u64; 8]; p * b];
    for i in 0..p {
        for j in 0..q {
            let h = phi[i * q + j];
            ensure!(h == 0 || valid(h, n), "pencil dual block mask");
            if h == 0 {
                continue;
            }
            let slice = t.contraction(0, h);
            let col_shift = j * c;
            let w0 = col_shift / 64;
            let sh = col_shift % 64;
            for (r, &val) in slice.iter().enumerate() {
                let bits = u64::from(val);
                mat[i * b + r][w0] |= bits << sh;
                if sh != 0 && w0 + 1 < 8 && (c + sh > 64) {
                    mat[i * b + r][w0 + 1] |= bits >> (64 - sh);
                }
            }
        }
    }
    Ok(rank_512(mat))
}

fn check_inner_inverse(m: &[u32], g: &[u32]) -> bool {
    let apply = |v: u32, rows: &[u32]| ones(v).fold(0u32, |acc, i| acc ^ rows[i]);
    m.iter().all(|&row| apply(apply(row, g), m) == row)
}

impl Witness {
    pub fn payload_bytes(&self) -> usize {
        2 + self
            .cuts
            .iter()
            .map(|wc| {
                5 + match &wc.cut {
                    Cut::Contraction { .. } => 4,
                    Cut::Pencil { l, r, .. } => 9 + 4 * (l.len() + r.len()),
                    Cut::Block { phi, .. } => 2 + 4 * phi.len(),
                    Cut::Inverse { g, .. } => 13 + 4 * g.iter().map(Vec::len).sum::<usize>(),
                }
            })
            .sum::<usize>()
    }

    /// Wire payload (excluding opcode `35`, `axis`, and outer varint length):
    /// `cut_count: u16 LE`, followed by `cut_count` entries of
    /// `(weight: u32 LE, kind: u8, body...)`:
    /// - `kind = 0` (`Contraction`): `h: u32 LE`
    /// - `kind = 1` (`Pencil`): `u0: u32 LE, u1: u32 LE, n: u8, L: [u32; n] LE, R: [u32; n] LE`
    /// - `kind = 2` (`Block`): `p: u8, q: u8, phi: [u32; p*q] LE`
    /// - `kind = 3` (`Inverse`): `h: [u32; 3] LE, width: u8, G: [[u32; width]; 3] LE`
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        check_shape(self)?;
        let mut out = Vec::new();
        out.extend_from_slice(&(self.cuts.len() as u16).to_le_bytes());
        for wc in &self.cuts {
            out.extend_from_slice(&wc.weight.to_le_bytes());
            match &wc.cut {
                Cut::Contraction { h } => {
                    out.push(0);
                    out.extend_from_slice(&h.to_le_bytes());
                }
                Cut::Pencil { u0, u1, l, r } => {
                    out.push(1);
                    out.extend_from_slice(&u0.to_le_bytes());
                    out.extend_from_slice(&u1.to_le_bytes());
                    out.push(l.len() as u8);
                    for &v in l {
                        out.extend_from_slice(&v.to_le_bytes());
                    }
                    for &v in r {
                        out.extend_from_slice(&v.to_le_bytes());
                    }
                }
                Cut::Block { p, q, phi } => {
                    out.push(2);
                    out.push(*p);
                    out.push(*q);
                    for &h in phi {
                        out.extend_from_slice(&h.to_le_bytes());
                    }
                }
                Cut::Inverse { h, g } => {
                    out.push(3);
                    for &mask in h {
                        out.extend_from_slice(&mask.to_le_bytes());
                    }
                    out.push(g[0].len() as u8);
                    for mat in g {
                        for &v in mat {
                            out.extend_from_slice(&v.to_le_bytes());
                        }
                    }
                }
            }
            ensure!(out.len() <= MAX_BYTES, "pencil dual payload too large");
        }
        Ok(out)
    }

    pub(crate) fn unpack(mut buf: &[u8]) -> Result<Box<Self>> {
        ensure!(buf.len() <= MAX_BYTES, "pencil dual payload too large");
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
            let (head, tail) = b
                .split_at_checked(n)
                .context("truncated pencil dual payload")?;
            *b = tail;
            Ok(head)
        }
        fn take_u32(b: &mut &[u8]) -> Result<u32> {
            Ok(u32::from_le_bytes(take(b, 4)?.try_into().unwrap()))
        }
        fn take_vec(b: &mut &[u8], n: usize) -> Result<Vec<u32>> {
            let mut v = Vec::with_capacity(n);
            for _ in 0..n {
                v.push(take_u32(b)?);
            }
            Ok(v)
        }
        let count = u16::from_le_bytes(take(&mut buf, 2)?.try_into().unwrap()) as usize;
        ensure!(
            (1..=MAX_CUTS).contains(&count),
            "pencil dual cut count"
        );
        let mut cuts = Vec::with_capacity(count);
        for _ in 0..count {
            let weight = take_u32(&mut buf)?;
            ensure!(weight > 0, "pencil dual zero weight");
            let kind = take(&mut buf, 1)?[0];
            let cut = match kind {
                0 => Cut::Contraction {
                    h: take_u32(&mut buf)?,
                },
                1 => {
                    let u0 = take_u32(&mut buf)?;
                    let u1 = take_u32(&mut buf)?;
                    let n = take(&mut buf, 1)?[0] as usize;
                    ensure!(
                        (1..=MAX_PENCIL_DIM).contains(&n),
                        "pencil dual matrix size"
                    );
                    let l = take_vec(&mut buf, n)?;
                    let r = take_vec(&mut buf, n)?;
                    Cut::Pencil { u0, u1, l, r }
                }
                2 => {
                    let p = take(&mut buf, 1)?[0];
                    let q = take(&mut buf, 1)?[0];
                    ensure!(
                        (1..=MAX_BLOCK_DIM).contains(&(p as usize))
                            && (1..=MAX_BLOCK_DIM).contains(&(q as usize)),
                        "pencil dual block shape"
                    );
                    let phi = take_vec(&mut buf, p as usize * q as usize)?;
                    Cut::Block { p, q, phi }
                }
                3 => {
                    let h = [take_u32(&mut buf)?, take_u32(&mut buf)?, take_u32(&mut buf)?];
                    let width = take(&mut buf, 1)?[0] as usize;
                    ensure!(
                        (1..=MAX_PENCIL_DIM).contains(&width),
                        "pencil dual inverse width"
                    );
                    let g = [
                        take_vec(&mut buf, width)?,
                        take_vec(&mut buf, width)?,
                        take_vec(&mut buf, width)?,
                    ];
                    Cut::Inverse { h, g }
                }
                _ => bail!("unknown pencil dual cut kind"),
            };
            cuts.push(WeightedCut { weight, cut });
        }
        ensure!(buf.is_empty(), "trailing pencil dual payload");
        let w = Box::new(Self { cuts });
        check_shape(&w)?;
        Ok(w)
    }

    /// Compute `(demand, peak)` on an already-oriented tensor (`axis = 0`),
    /// independently checking every cut and returning `demand.div_ceil(peak)`.
    pub fn lower_oriented(&self, t: &TensorF2) -> Result<usize> {
        t.validate()?;
        check_shape(self)?;
        let [a, b, c] = t.dims;
        ensure!(a <= MAX_AXIS_DIM, "pencil dual axis dimension");
        let n_vecs = 1usize << a;
        let mut loads = vec![0u128; n_vecs];
        let mut demand = 0u128;

        for wc in &self.cuts {
            let weight = u128::from(wc.weight);
            let cut_demand = match &wc.cut {
                Cut::Contraction { h } => {
                    ensure!(valid(*h, a), "pencil dual contraction mask");
                    let d = rank(t.contraction(0, *h));
                    for (x, load) in loads.iter_mut().enumerate().skip(1) {
                        if parity(*h, x as u32) != 0 {
                            *load = load.checked_add(weight).context("pencil dual overflow")?;
                        }
                    }
                    d
                }
                Cut::Pencil { u0, u1, l, r } => {
                    ensure!(
                        valid(*u0, a) && valid(*u1, a) && u0 != u1,
                        "pencil dual masks"
                    );
                    let n = l.len();
                    ensure!(
                        n <= b
                            && n <= c
                            && l.iter().all(|&v| valid(v, b))
                            && r.iter().all(|&v| valid(v, c)),
                        "pencil dual projection range"
                    );
                    let m0 = t.contraction(0, *u0);
                    let m1 = t.contraction(0, *u1);
                    let id = mul_lmr(l, &m0, r);
                    ensure!(
                        id.iter().enumerate().all(|(i, &row)| row == (1u32 << i)),
                        "pencil dual anchor is not identity"
                    );
                    let x_mat = mul_lmr(l, &m1, r);
                    let d = pencil_demand(&x_mat);
                    for (x, load) in loads.iter_mut().enumerate().skip(1) {
                        if parity(*u0, x as u32) != 0 || parity(*u1, x as u32) != 0 {
                            *load = load.checked_add(weight).context("pencil dual overflow")?;
                        }
                    }
                    d
                }
                Cut::Block { p, q, phi } => {
                    let (p, q) = (*p as usize, *q as usize);
                    let d = block_flat_rank(t, p, q, phi)?;
                    let mut rows = [0u32; MAX_BLOCK_DIM];
                    for (x, load) in loads.iter_mut().enumerate().skip(1) {
                        for (i, slot) in rows[..p].iter_mut().enumerate() {
                            let mut rm = 0u32;
                            for j in 0..q {
                                rm |= parity(phi[i * q + j], x as u32) << j;
                            }
                            *slot = rm;
                        }
                        let cost = rank(rows[..p].iter().copied()) as u128;
                        if cost > 0 {
                            let inc = weight.checked_mul(cost).context("pencil dual overflow")?;
                            *load = load.checked_add(inc).context("pencil dual overflow")?;
                        }
                    }
                    d
                }
                Cut::Inverse { h, g } => {
                    ensure!(
                        h.iter().all(|&mask| valid(mask, a))
                            && g.iter().all(|mat| {
                                mat.len() == c && mat.iter().all(|&v| u64::from(v) < (1u64 << b))
                            }),
                        "pencil dual inverse coordinates"
                    );
                    for j in 0..c {
                        ensure!(
                            (g[0][j] ^ g[1][j] ^ g[2][j]) == 0,
                            "pencil dual inverse sum nonzero"
                        );
                    }
                    let mut d = 0usize;
                    for (&mask, mat) in h.iter().zip(g.iter()) {
                        let m = t.contraction(0, mask);
                        ensure!(check_inner_inverse(&m, mat), "pencil dual invalid inverse");
                        d += rank(m);
                    }
                    for (x, load) in loads.iter_mut().enumerate().skip(1) {
                        let hits = (parity(h[0], x as u32)
                            + parity(h[1], x as u32)
                            + parity(h[2], x as u32))
                        .min(2) as u128;
                        if hits > 0 {
                            let inc = weight.checked_mul(hits).context("pencil dual overflow")?;
                            *load = load.checked_add(inc).context("pencil dual overflow")?;
                        }
                    }
                    d
                }
            };
            let inc = weight
                .checked_mul(cut_demand as u128)
                .context("pencil dual overflow")?;
            demand = demand.checked_add(inc).context("pencil dual overflow")?;
        }

        let peak = loads[1..].iter().copied().max().unwrap_or(0);
        ensure!(peak > 0, "pencil dual empty load");
        Ok(usize::try_from(demand.div_ceil(peak)).unwrap_or(usize::MAX))
    }

    pub fn lower(&self, t: &TensorF2, axis: usize) -> Result<usize> {
        ensure!(axis < 3, "invalid axis");
        self.lower_oriented(&oriented(t, axis))
    }
}

pub(crate) fn verify(t: &TensorF2, axis: usize, r: usize, w: &Witness) -> Result<()> {
    ensure!(axis < 3, "invalid axis");
    ensure!(
        w.lower_oriented(&oriented(t, axis))? > r,
        "no pencil dual contradiction"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Step, encode, verify_bytes};

    fn mm(m: usize, n: usize, p: usize) -> TensorF2 {
        let mut t = TensorF2::zero([m * n, n * p, m * p]);
        for i in 0..m {
            for j in 0..n {
                for k in 0..p {
                    t.add([1 << (i * n + j), 1 << (j * p + k), 1 << (i * p + k)]);
                }
            }
        }
        t
    }

    fn invert_sq(mut a: Vec<u32>) -> Vec<u32> {
        let n = a.len();
        let mut b: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
        for col in 0..n {
            let piv = (col..n).find(|&r| (a[r] >> col) & 1 != 0).unwrap();
            a.swap(col, piv);
            b.swap(col, piv);
            for r in 0..n {
                if r != col && (a[r] >> col) & 1 != 0 {
                    a[r] ^= a[col];
                    b[r] ^= b[col];
                }
            }
        }
        b
    }

    fn extract_pencil_lr(m0: &[u32]) -> (Vec<u32>, Vec<u32>) {
        let mut piv = [0u32; 32];
        let mut rows = Vec::new();
        let mut cols = Vec::new();
        for (i, &r) in m0.iter().enumerate() {
            let mut v = r;
            while v != 0 {
                let c = v.trailing_zeros() as usize;
                if piv[c] == 0 {
                    piv[c] = v;
                    rows.push(i);
                    cols.push(c);
                    break;
                }
                v ^= piv[c];
            }
        }
        let n = rows.len();
        let sub: Vec<u32> = rows
            .iter()
            .map(|&ri| {
                cols.iter()
                    .enumerate()
                    .fold(0u32, |acc, (j, &cj)| acc | (((m0[ri] >> cj) & 1) << j))
            })
            .collect();
        let inv = invert_sq(sub);
        let l: Vec<u32> = inv
            .iter()
            .map(|&row| ones(row).fold(0u32, |acc, idx| acc | (1u32 << rows[idx])))
            .collect();
        let r: Vec<u32> = cols.iter().map(|&c| 1u32 << c).collect();
        debug_assert_eq!(l.len(), n);
        (l, r)
    }

    #[test]
    fn mm225_analytical_certificate_round_trips_and_rejects_tampering() {
        let t = mm(2, 2, 5);
        // Analytical proof for ALL MM<2,2,n>:
        // weight 2 on 2x2 block flattening (D = 4n) + weight 1 on the 9 type-(1,2,2) pencils (D = 3n).
        let mut cuts = vec![WeightedCut {
            weight: 2,
            cut: Cut::Block {
                p: 2,
                q: 2,
                phi: vec![1, 2, 4, 8],
            },
        }];
        let mut pencil_count = 0;
        for h1 in 1u32..16 {
            for h2 in (h1 + 1)..16 {
                let h3 = h1 ^ h2;
                if h3 < h2 {
                    continue;
                }
                let r1 = rank(t.contraction(0, h1));
                let r2 = rank(t.contraction(0, h2));
                let r3 = rank(t.contraction(0, h3));
                let mut sorted = [r1, r2, r3];
                sorted.sort_unstable();
                if sorted != [5, 10, 10] {
                    continue;
                }
                let (u0, u1) = if r1 == 10 {
                    (h1, h2)
                } else if r2 == 10 {
                    (h2, h1)
                } else {
                    (h3, h1)
                };
                let (l, r) = extract_pencil_lr(&t.contraction(0, u0));
                cuts.push(WeightedCut {
                    weight: 1,
                    cut: Cut::Pencil { u0, u1, l, r },
                });
                pencil_count += 1;
            }
        }
        assert_eq!(pencil_count, 9);
        let w = Box::new(Witness { cuts });
        assert_eq!(w.payload_bytes(), w.pack().unwrap().len());
        assert_eq!(w.lower(&t, 0).unwrap(), 18);

        let step = Step::PencilDual(0, w.clone());
        let (bytes, _) = encode(&t, 17, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 17, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded.name(), "PencilDual");
        assert_eq!(decoded.cells(), 0);
        // Must not prove cap = 18 (exact rank is 18).
        assert!(verify_bytes(&t, 18, &bytes).is_err());

        // Check exact opcode prefix: [35, axis=0, ...]
        let raw = crate::checkpoint_steps(&step).unwrap();
        assert_eq!(&raw[..2], &[35, 0]);

        // Negative: bad axis
        assert!(crate::verify(&t, 17, &Step::PencilDual(3, w.clone())).is_err());

        // Negative: wrong L * M0 * R != I_n
        let mut bad_l = w.clone();
        if let Cut::Pencil { l, .. } = &mut bad_l.cuts[1].cut {
            l[0] ^= l[1];
        }
        assert!(crate::verify(&t, 17, &Step::PencilDual(0, bad_l)).is_err());

        // Negative: identical u0, u1
        let mut same_u = w.clone();
        if let Cut::Pencil { u0, u1, .. } = &mut same_u.cuts[1].cut {
            *u1 = *u0;
        }
        assert!(crate::verify(&t, 17, &Step::PencilDual(0, same_u)).is_err());

        // Negative: out-of-range L bit
        let mut oob_l = w.clone();
        if let Cut::Pencil { l, .. } = &mut oob_l.cuts[1].cut {
            l[0] |= 1 << 10;
        }
        assert!(crate::verify(&t, 17, &Step::PencilDual(0, oob_l)).is_err());

        // Negative: zero weight in wire format
        let mut bad_pack = w.pack().unwrap();
        bad_pack[2..6].copy_from_slice(&0u32.to_le_bytes());
        assert!(Witness::unpack(&bad_pack).is_err());

        // Negative: trailing byte
        let mut trailing = w.pack().unwrap();
        trailing.push(0);
        assert!(Witness::unpack(&trailing).is_err());

        // Negative: empty cut list
        assert!(Witness::unpack(&0u16.to_le_bytes()).is_err());
        // Negative: > MAX_CUTS
        assert!(Witness::unpack(&((MAX_CUTS as u16) + 1).to_le_bytes()).is_err());

        // Negative: tampered compressed certificate byte
        let mut tampered = bytes.clone();
        tampered[8] ^= 1;
        assert!(verify_bytes(&t, 17, &tampered).is_err());
    }

    #[test]
    fn contraction_inverse_koszul_and_large_weight_safety() {
        // Diagonal 3x3x3 tensor: Contraction(h=0b111) gives rank 3, large weight exercises u128.
        let mut d3 = TensorF2::zero([3, 3, 3]);
        for i in 0..3 {
            d3.add([1 << i; 3]);
        }
        let w_contr = Box::new(Witness {
            cuts: vec![WeightedCut {
                weight: u32::MAX,
                cut: Cut::Contraction { h: 0b111 },
            }],
        });
        assert_eq!(w_contr.lower(&d3, 0).unwrap(), 3);
        let (bytes, _) = encode(&d3, 2, &Step::PencilDual(0, w_contr.clone())).unwrap();
        assert_eq!(verify_bytes(&d3, 2, &bytes).unwrap().0, Step::PencilDual(0, w_contr));

        // Inverse triple cut on diag3: M(1)=diag(1,0,0), M(2)=diag(0,1,0), M(4)=diag(0,0,1).
        // With G0=diag(1,1,0), G1=diag(0,1,1), G2=diag(1,0,1): G0+G1+G2=0 and M_k G_k M_k = M_k!
        let g0 = vec![0b001, 0b010, 0b000];
        let g1 = vec![0b000, 0b010, 0b100];
        let g2 = vec![0b001, 0b000, 0b100];
        let w_inv = Box::new(Witness {
            cuts: vec![WeightedCut {
                weight: 1,
                cut: Cut::Inverse {
                    h: [1, 2, 4],
                    g: [g0, g1, g2],
                },
            }],
        });
        // demand = 1 + 1 + 1 = 3, peak = 2 -> ceil(3/2) = 2
        assert_eq!(w_inv.lower(&d3, 0).unwrap(), 2);
        let (ib, _) = encode(&d3, 1, &Step::PencilDual(0, w_inv.clone())).unwrap();
        assert_eq!(verify_bytes(&d3, 1, &ib).unwrap().0, Step::PencilDual(0, w_inv.clone()));

        // Tamper G2 so G0+G1+G2 != 0
        let mut bad_sum = w_inv.clone();
        if let Cut::Inverse { g, .. } = &mut bad_sum.cuts[0].cut {
            g[2][0] ^= 0b100;
        }
        assert!(bad_sum.lower(&d3, 0).is_err());

        // Tamper G0 so M0 G0 M0 != M0 (but keep sum 0)
        let mut bad_inner = w_inv.clone();
        if let Cut::Inverse { g, .. } = &mut bad_inner.cuts[0].cut {
            g[0][0] ^= 0b001;
            g[2][0] ^= 0b001;
        }
        assert!(bad_inner.lower(&d3, 0).is_err());

        // Wrong inverse width
        let mut bad_w = w_inv;
        if let Cut::Inverse { g, .. } = &mut bad_w.cuts[0].cut {
            for m in g {
                m.pop();
            }
        }
        assert!(bad_w.lower(&d3, 0).is_err());

        // Koszul k=4 (Lambda^1 -> Lambda^2, 4x6 block with zero entries) on MM 2x2x2.
        let m222 = mm(2, 2, 2);
        let rows_s = [1u32, 2, 4, 8];
        let cols_s = [3u32, 5, 6, 9, 10, 12];
        let mut phi = Vec::with_capacity(24);
        for &rs in &rows_s {
            for &cs in &cols_s {
                phi.push(if rs & cs == rs { cs ^ rs } else { 0 });
            }
        }
        let w_kos = Box::new(Witness {
            cuts: vec![WeightedCut {
                weight: 1,
                cut: Cut::Block { p: 4, q: 6, phi },
            }],
        });
        let lb = w_kos.lower(&m222, 0).unwrap();
        assert!(lb >= 5 && lb <= 7, "unexpected Koszul(4) LB {lb}");
        let (kb, _) = encode(&m222, lb - 1, &Step::PencilDual(0, w_kos.clone())).unwrap();
        assert_eq!(verify_bytes(&m222, lb - 1, &kb).unwrap().0, Step::PencilDual(0, w_kos.clone()));

        // Negative: invalid block mask (out of range for d_a = 4)
        let mut bad_block = w_kos;
        if let Cut::Block { phi, .. } = &mut bad_block.cuts[0].cut {
            phi[0] = 16;
        }
        assert!(bad_block.lower(&m222, 0).is_err());
    }
}
