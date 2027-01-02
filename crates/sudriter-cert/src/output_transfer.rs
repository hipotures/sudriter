//! Zero-trust verifier and wire codec for `OutputTransfer` (SDT v2 opcode 39).
//!
//! Universal Astra Rule B ("Transfer of output tests and coupled substitution")
//! and Rule C ("Binary support obstruction for the three-mask case", C1-C4)
//! over any binary tensor `T : A x B -> C` with an arbitrary axis permutation.
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[39, perm: u8 (0..=5), meta_len: varint, meta_bytes..., child_0, ..., child_{k-1}]`
//! where each `child_i` is a full recursive SDT v2 `Step` proof verified on the
//! corresponding projected sub-tensor `P_G` at cap `l_g - 1`, certifying
//! `tensorRank_2(P_G) >= l_g`.
use crate::{
    Step, TensorF2, ones, rank,
    simultaneous_lifts::{Gf2Ext, is_irreducible_poly, slice_k},
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub const MAX_BYTES: usize = 131_072;
pub const MAX_DEG: u8 = 16;
pub const MAX_AXIS_DIM: usize = 12;
pub const MAX_TRANSFERS: usize = 8;
pub const MAX_CHILDREN: usize = 256;
pub const MAX_FIBRES: usize = 4_096;
const MAX_MODE1_A: usize = 11;
const MAX_MODE1_B: usize = 14;
const MAX_MODE1_C: usize = 10;
const MAX_FREE_B: usize = 14;
const MAX_CHARGE_S: usize = 6;
const MAX_INTERNAL_S: usize = 7;
const MAX_PLANE_H_DIM: usize = 10;
const MAX_POINTS: usize = 24;
const MAX_LINES: usize = 60;
const MAX_RECT_BASIS: usize = 9;
const WIRE_VERSION: u8 = 1;
const FAST_FIELD_MAX_DEG: u8 = 12;

pub const PERMS: [[u8; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

pub fn perm_index(perm: [u8; 3]) -> Result<u8> {
    PERMS
        .iter()
        .position(|&p| p == perm)
        .map(|i| i as u8)
        .context("output transfer invalid axis permutation")
}

pub fn perm_from_index(idx: u8) -> Result<[u8; 3]> {
    PERMS
        .get(usize::from(idx))
        .copied()
        .context("output transfer axis permutation index out of range")
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChildRef {
    pub l_g: u16,
    pub child_idx: u16,
    pub order: Option<Vec<u8>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Mode {
    /// Standalone Rule B contradiction, with optional coupled-substitution
    /// fibre records when `d == e` is forced.
    RuleB { coupled: Option<Vec<Option<ChildRef>>> },
    /// Rule B + Rule C (three-mask binary support obstruction, C1-C4).
    RuleBC {
        pts: Vec<Option<ChildRef>>,
        planes_left: Vec<Option<ChildRef>>,
        planes_right: Vec<Option<ChildRef>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub degree: u8,
    pub poly: u32,
    pub masks: Vec<Vec<u32>>,
    pub transfers: Vec<Vec<Vec<u32>>>,
    pub free: bool,
    pub mode: Mode,
    pub children: Vec<Step>,
}

/// Decoded metadata header prior to reading `num_children` child `Step`s.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessMeta {
    pub perm: [u8; 3],
    pub degree: u8,
    pub poly: u32,
    pub masks: Vec<Vec<u32>>,
    pub transfers: Vec<Vec<Vec<u32>>>,
    pub free: bool,
    pub mode: Mode,
}

/// Fast `GF(2^deg)` wrapper around a verified `Gf2Ext`.
/// Builds log/exp tables for `deg <= 12` (verified against `Gf2Ext::mul`);
/// delegates directly to `Gf2Ext` for `deg > 12`.
#[derive(Clone, Debug)]
pub struct FastField {
    gf: Gf2Ext,
    log: Vec<u16>,
    exp: Vec<u16>,
}

fn distinct_prime_factors(mut n: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let mut d = 2u32;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.push(n);
    }
    out
}

impl FastField {
    pub fn new(deg: u8, poly: u32) -> Result<Self> {
        let gf = Gf2Ext::new(deg, poly)?;
        if deg > FAST_FIELD_MAX_DEG {
            return Ok(Self {
                gf,
                log: Vec::new(),
                exp: Vec::new(),
            });
        }
        let n = 1usize << deg;
        let order = (n - 1) as u32;
        let primes = distinct_prime_factors(order);
        let pow = |mut base: u32, mut e: u32| -> u32 {
            let mut acc = 1u32;
            while e != 0 {
                if e & 1 != 0 {
                    acc = gf.mul(acc, base);
                }
                base = gf.mul(base, base);
                e >>= 1;
            }
            acc
        };
        let mut generator = 1u32;
        if order > 1 {
            let mut found = None;
            for cand in 2..n as u32 {
                if primes.iter().all(|&p| pow(cand, order / p) != 1) {
                    found = Some(cand);
                    break;
                }
            }
            generator = found.context("output transfer irreducible polynomial has no generator")?;
        }
        let mut exp = vec![0u16; 2 * (n - 1)];
        let mut log = vec![0u16; n];
        let mut x = 1u32;
        for i in 0..(n - 1) {
            ensure!(x != 0 && (x as usize) < n, "output transfer field table");
            exp[i] = x as u16;
            exp[i + (n - 1)] = x as u16;
            log[x as usize] = i as u16;
            x = gf.mul(x, generator);
        }
        ensure!(x == 1, "output transfer generator cycle mismatch");
        Ok(Self { gf, log, exp })
    }

    #[inline]
    pub const fn gf(&self) -> Gf2Ext {
        self.gf
    }

    #[inline]
    pub const fn deg(&self) -> u8 {
        self.gf.deg()
    }

    #[inline]
    pub const fn limit(&self) -> u32 {
        self.gf.limit()
    }

    #[inline]
    pub fn mul(&self, a: u32, b: u32) -> u32 {
        if a == 0 || b == 0 {
            return 0;
        }
        if self.exp.is_empty() {
            return self.gf.mul(a, b);
        }
        let idx = usize::from(self.log[a as usize]) + usize::from(self.log[b as usize]);
        u32::from(self.exp[idx])
    }

    #[inline]
    pub fn inv(&self, a: u32) -> Option<u32> {
        if a == 0 || a >= self.limit() {
            return None;
        }
        if self.exp.is_empty() {
            return self.gf.inv(a);
        }
        let order = (1usize << self.deg()) - 1;
        Some(u32::from(self.exp[order - usize::from(self.log[a as usize])]))
    }

    #[inline]
    pub fn mac_in_place(&self, dst: &mut [u32], coeff: u32, src: &[u32]) {
        if coeff == 0 {
            return;
        }
        if coeff == 1 {
            for (d, &s) in dst.iter_mut().zip(src) {
                *d ^= s;
            }
        } else {
            for (d, &s) in dst.iter_mut().zip(src) {
                if s != 0 {
                    *d ^= self.mul(coeff, s);
                }
            }
        }
    }

    pub fn dot(&self, u: &[u32], v: &[u32]) -> u32 {
        let mut acc = 0u32;
        for (&a, &b) in u.iter().zip(v) {
            if a != 0 && b != 0 {
                acc ^= self.mul(a, b);
            }
        }
        acc
    }

    pub fn rank(&self, rows: &[Vec<u32>], ncols: usize) -> usize {
        if rows.is_empty() || ncols == 0 {
            return 0;
        }
        let mut pivs: Vec<(usize, Vec<u32>)> = Vec::with_capacity(ncols.min(rows.len()));
        for row in rows {
            let mut v = row.clone();
            if self.insert_pivot(&mut pivs, &mut v, ncols) && pivs.len() == ncols {
                return ncols;
            }
        }
        pivs.len()
    }

    pub fn insert_pivot(
        &self,
        pivs: &mut Vec<(usize, Vec<u32>)>,
        v: &mut Vec<u32>,
        ncols: usize,
    ) -> bool {
        for (pc, pr) in pivs.iter() {
            let coeff = v[*pc];
            if coeff != 0 {
                self.mac_in_place(v, coeff, pr);
            }
        }
        let Some(k) = v[..ncols].iter().position(|&x| x != 0) else {
            return false;
        };
        let inv = self.inv(v[k]).expect("nonzero field element");
        if inv != 1 {
            for x in &mut v[k..ncols] {
                if *x != 0 {
                    *x = self.mul(inv, *x);
                }
            }
        }
        let pos = pivs.partition_point(|(pc, _)| *pc < k);
        pivs.insert(pos, (k, std::mem::take(v)));
        true
    }

    pub fn rref_cols(&self, rows: &[Vec<u32>], pivot_cols: usize) -> Vec<(usize, Vec<u32>)> {
        let mut pivs: Vec<(usize, Vec<u32>)> = Vec::new();
        for row in rows {
            let mut v = row.clone();
            for (pc, pr) in &pivs {
                let coeff = v[*pc];
                if coeff != 0 {
                    self.mac_in_place(&mut v, coeff, pr);
                }
            }
            let Some(k) = v[..pivot_cols].iter().position(|&x| x != 0) else {
                continue;
            };
            let inv = self.inv(v[k]).expect("nonzero field element");
            if inv != 1 {
                for x in &mut v {
                    if *x != 0 {
                        *x = self.mul(inv, *x);
                    }
                }
            }
            for (_, pr) in &mut pivs {
                let coeff = pr[k];
                if coeff != 0 {
                    self.mac_in_place(pr, coeff, &v);
                }
            }
            let pos = pivs.partition_point(|(pc, _)| *pc < k);
            pivs.insert(pos, (k, v));
        }
        pivs
    }

    pub fn nullspace(&self, rows: &[Vec<u32>], ncols: usize) -> Vec<Vec<u32>> {
        let pivs = self.rref_cols(rows, ncols);
        let mut is_piv = vec![false; ncols];
        for &(pc, _) in &pivs {
            is_piv[pc] = true;
        }
        let mut out = Vec::with_capacity(ncols.saturating_sub(pivs.len()));
        for free in 0..ncols {
            if is_piv[free] {
                continue;
            }
            let mut vec = vec![0u32; ncols];
            vec[free] = 1;
            for (pc, pr) in &pivs {
                vec[*pc] = pr[free];
            }
            out.push(vec);
        }
        out
    }

    pub fn solve(&self, cols: &[Vec<u32>], rhs: &[u32]) -> Option<Vec<u32>> {
        let n = cols.len();
        let m = rhs.len();
        if n == 0 {
            return rhs.iter().all(|&x| x == 0).then_some(Vec::new());
        }
        let mut aug = Vec::with_capacity(m);
        for (r, &y) in rhs.iter().enumerate() {
            let mut row = Vec::with_capacity(n + 1);
            for col in cols {
                row.push(col[r]);
            }
            row.push(y);
            aug.push(row);
        }
        let pivs = self.rref_cols(&aug, n);
        let mut w = vec![0u32; n];
        for (pc, pr) in &pivs {
            w[*pc] = pr[n];
        }
        let mut check = vec![0u32; m];
        for (&coeff, col) in w.iter().zip(cols) {
            if coeff != 0 {
                self.mac_in_place(&mut check, coeff, col);
            }
        }
        (check == rhs).then_some(w)
    }

    pub fn rank_3x3(&self, rows: &[[u32; 3]; 3]) -> usize {
        let mut mat = *rows;
        let mut rk = 0usize;
        for col in 0..3 {
            let Some(piv_rel) = (rk..3).find(|&r| mat[r][col] != 0) else {
                continue;
            };
            mat.swap(rk, piv_rel);
            let inv = self.inv(mat[rk][col]).expect("nonzero field element");
            if inv != 1 {
                for v in &mut mat[rk][col..3] {
                    if *v != 0 {
                        *v = self.mul(inv, *v);
                    }
                }
            }
            for r in (rk + 1)..3 {
                let factor = mat[r][col];
                if factor != 0 {
                    for c in col..3 {
                        let s = mat[rk][c];
                        if s != 0 {
                            mat[r][c] ^= self.mul(factor, s);
                        }
                    }
                }
            }
            rk += 1;
        }
        rk
    }

    fn projective3(&self, v: [u32; 3]) -> Option<[u32; 3]> {
        let first = v.into_iter().find(|&x| x != 0)?;
        let inv = self.inv(first)?;
        Some([
            self.mul(inv, v[0]),
            self.mul(inv, v[1]),
            self.mul(inv, v[2]),
        ])
    }

    fn plane_normal(&self, u: [u32; 3], v: [u32; 3]) -> Option<[u32; 3]> {
        let n = [
            self.mul(u[1], v[2]) ^ self.mul(u[2], v[1]),
            self.mul(u[2], v[0]) ^ self.mul(u[0], v[2]),
            self.mul(u[0], v[1]) ^ self.mul(u[1], v[0]),
        ];
        self.projective3(n)
    }
}

/// Canonical descending-pivot RREF basis of binary vectors (ascending pivot order).
pub fn bbase_desc(xs: &[u32]) -> Vec<u32> {
    let mut pivs: Vec<(usize, u32)> = Vec::new();
    for &raw in xs {
        let mut x = raw;
        while x != 0 {
            let j = 31 - x.leading_zeros() as usize;
            if let Some(pos) = pivs.iter().position(|&(p, _)| p == j) {
                x ^= pivs[pos].1;
            } else {
                let pos = pivs.partition_point(|&(p, _)| p < j);
                pivs.insert(pos, (j, x));
                break;
            }
        }
    }
    let len = pivs.len();
    for idx in 0..len {
        let (j, pj) = pivs[idx];
        for other in &mut pivs[idx + 1..] {
            if (other.1 >> j) & 1 != 0 {
                other.1 ^= pj;
            }
        }
    }
    pivs.into_iter().map(|(_, v)| v).collect()
}

/// Canonical binary basis of `(span_{F_2} vecs)^perp` in `F_2^n` using descending pivots.
pub fn bnull_desc(vecs: &[u32], n: usize) -> Vec<u32> {
    let basis = bbase_desc(vecs);
    let pivs: Vec<(usize, u32)> = basis
        .into_iter()
        .map(|x| (31 - x.leading_zeros() as usize, x))
        .collect();
    let mut is_piv = 0u32;
    for &(pc, _) in &pivs {
        is_piv |= 1u32 << pc;
    }
    let mut out = Vec::with_capacity(n.saturating_sub(pivs.len()));
    for i in 0..n {
        if (is_piv >> i) & 1 != 0 {
            continue;
        }
        let mut h = 1u32 << i;
        for &(pc, r) in &pivs {
            if (r >> i) & 1 != 0 {
                h |= 1u32 << pc;
            }
        }
        out.push(h);
    }
    out
}

/// Transpose a list of `n`-bit binary rows into `n` binary columns.
pub fn btranspose(rows: &[u32], n: usize) -> Vec<u32> {
    let mut out = vec![0u32; n];
    for (i, &r) in rows.iter().enumerate() {
        for j in ones(r) {
            out[j] |= 1u32 << i;
        }
    }
    out
}

#[inline]
fn lin_u32(rows: &[u32], x: u32) -> u32 {
    let mut acc = 0u32;
    for i in ones(x) {
        acc ^= rows[i];
    }
    acc
}

#[inline]
fn kval(mask: &[u32], u: u32) -> u32 {
    let mut acc = 0u32;
    for i in ones(u) {
        acc ^= mask[i];
    }
    acc
}

/// Columns `o in 0..c` of `M` (`b x c`), each a length-`b` vector in `B_K^*`.
pub fn slice_cols(mat: &[Vec<u32>], c: usize) -> Vec<Vec<u32>> {
    let b = mat.len();
    (0..c)
        .map(|o| (0..b).map(|j| mat[j][o]).collect())
        .collect()
}

/// Concatenate `H(e_o) = (T_{u_0}^* e_o, ..., T_{u_{k-1}}^* e_o)` for `o in 0..c`.
pub fn trans_matrix(t: &TensorF2, masks: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let [_, b, c] = t.dims;
    let k = masks.len();
    let mats: Vec<Vec<Vec<u32>>> = masks.iter().map(|m| slice_k(t, m)).collect();
    let mut out = Vec::with_capacity(c);
    for o in 0..c {
        let mut row = Vec::with_capacity(k * b);
        for mat in &mats {
            for j in 0..b {
                row.push(mat[j][o]);
            }
        }
        out.push(row);
    }
    out
}

/// Verify binary injectivity for `k == 3`: for every nonzero binary `x in F_2^b`,
/// `(T_{u_0} x, T_{u_1} x, T_{u_2} x)` are `K`-linearly independent.
pub fn check_free_word(k: &FastField, mats: &[Vec<Vec<u32>>], b: usize, c: usize) -> bool {
    if mats.len() != 3 || b > MAX_FREE_B || c < 3 {
        return false;
    }
    if b == 0 {
        return true;
    }
    let mut cur = [vec![0u32; c], vec![0u32; c], vec![0u32; c]];
    let mut buf = [vec![0u32; c], vec![0u32; c], vec![0u32; c]];
    let mut prev = 0u32;
    let total = 1u32 << b;
    for step in 1..total {
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        for m in 0..3 {
            let src = &mats[m][bit];
            for (d, &s) in cur[m].iter_mut().zip(src) {
                *d ^= s;
            }
        }
        // Check 3 rows of length `c` have K-rank 3.
        for m in 0..3 {
            buf[m].copy_from_slice(&cur[m]);
        }
        let mut rk = 0usize;
        let mut pcols = [0usize; 3];
        for r in 0..3 {
            for pr in 0..rk {
                let pc = pcols[pr];
                let coeff = buf[r][pc];
                if coeff != 0 {
                    for o in pc..c {
                        let s = buf[pr][o];
                        if s != 0 {
                            buf[r][o] ^= k.mul(coeff, s);
                        }
                    }
                }
            }
            let Some(pc) = buf[r].iter().position(|&v| v != 0) else {
                return false;
            };
            let inv = k.inv(buf[r][pc]).expect("nonzero field element");
            if inv != 1 {
                for o in pc..c {
                    if buf[r][o] != 0 {
                        buf[r][o] = k.mul(inv, buf[r][o]);
                    }
                }
            }
            pcols[rk] = pc;
            rk += 1;
        }
        if rk < 3 {
            return false;
        }
    }
    true
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransferStats {
    pub k: usize,
    pub c: usize,
    pub y: usize,
    pub n: usize,
    pub free: bool,
}

impl TransferStats {
    /// Returns `(d_lo, e_hi)` forced by Rule B at cap `r`, where `d_lo` is the
    /// minimum required conductor dimension `dim D` and `e_hi` is the maximum
    /// allowed `dim E`. If `d_lo > e_hi`, Rule B yields an immediate contradiction.
    pub fn bounds_at(&self, r: usize) -> (isize, isize) {
        let c = self.c as isize;
        let y = self.y as isize;
        let ri = r as isize;
        let z = if self.free { (self.y.saturating_sub(2)) as isize } else { y };
        let req = if self.k == 2 {
            2 * c + y - ri
        } else {
            3 * (c + y) - 2 * ri - z
        };
        let d_lo = req.max(0);
        let e_hi = if ri < c {
            -1
        } else if self.n > 0 {
            c.min((ri - c) / (self.n as isize))
        } else {
            c
        };
        (d_lo, e_hi)
    }

    pub fn basic_lower_bound(&self) -> usize {
        let max_r = (self.k + 1) * (self.c + self.y) + 1;
        for r in self.c..=max_r {
            let (d_lo, e_hi) = self.bounds_at(r);
            if d_lo <= e_hi {
                return r;
            }
        }
        self.c
    }
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    let _ = perm_index(perm)?;
    Ok(perm.map(usize::from))
}

fn check_elem_vec(v: &[u32], len: usize, limit: u32, label: &str) -> Result<()> {
    ensure!(v.len() == len, "output transfer {label} length");
    ensure!(
        v.iter().all(|&x| x < limit),
        "output transfer {label} element out of field"
    );
    Ok(())
}

/// Verify all common Rule B premises (field, permutation, concision of B & C,
/// `F_2`-independence of `L`, transfer linear-relation preservation, stacked
/// rank `(n + 1) * c`, and optional binary injectivity).
pub fn verify_transfer_premises(
    r_tensor: &TensorF2,
    k_field: &FastField,
    masks: &[Vec<u32>],
    transfers: &[Vec<Vec<u32>>],
    free_req: bool,
) -> Result<(TransferStats, Vec<Vec<Vec<u32>>>, Vec<Vec<u32>>)> {
    let [a, b, c] = r_tensor.dims;
    let k = masks.len();
    ensure!(k == 2 || k == 3, "output transfer mask count must be 2 or 3");
    ensure!(
        (1..=MAX_AXIS_DIM).contains(&a) && (1..=32).contains(&b) && (1..=32).contains(&c),
        "output transfer tensor shape out of bounds"
    );
    let limit = k_field.limit();
    for m in masks {
        check_elem_vec(m, a, limit, "mask")?;
    }
    ensure!(transfers.len() <= MAX_TRANSFERS, "output transfer too many transfers");
    for tr in transfers {
        ensure!(tr.len() == k, "output transfer tuple size mismatch");
        for m in tr {
            check_elem_vec(m, a, limit, "transfer mask")?;
        }
    }
    ensure!(
        rank(masks[0].iter().copied()) == a,
        "output transfer L coordinates not F2-independent"
    );
    ensure!(
        r_tensor.support(2).len() == c,
        "output transfer mode C not concise"
    );
    ensure!(
        r_tensor.support(1).len() == b,
        "output transfer mode B not concise"
    );

    let mats: Vec<Vec<Vec<u32>>> = masks.iter().map(|m| slice_k(r_tensor, m)).collect();
    let mut old = Vec::with_capacity(k * c);
    for mat in &mats {
        old.extend(slice_cols(mat, c));
    }
    let rk_old = k_field.rank(&old, b);
    let y = b - rk_old;

    let mut stacked = trans_matrix(r_tensor, masks);
    let n = transfers.len();
    let mut all_families = Vec::with_capacity(n + 1);
    all_families.push(old.clone());
    for q in transfers {
        let mut new_cols = Vec::with_capacity(k * c);
        for m in q {
            new_cols.extend(slice_cols(&slice_k(r_tensor, m), c));
        }
        // Rank([OLD | NEW]) == rank(OLD) iff a single linear map F: B_K^* -> B_K^*
        // satisfies F(old[t]) = new[t] for all t in 0..k*c.
        let mut paired = Vec::with_capacity(k * c);
        for (o_row, n_row) in old.iter().zip(&new_cols) {
            let mut row = Vec::with_capacity(2 * b);
            row.extend_from_slice(o_row);
            row.extend_from_slice(n_row);
            paired.push(row);
        }
        ensure!(
            k_field.rank(&paired, 2 * b) == rk_old,
            "output transfer relation preservation failed"
        );
        stacked.extend(trans_matrix(r_tensor, q));
        all_families.push(new_cols);
    }
    if n > 0 {
        ensure!(
            (n + 1) * c <= k * b && k_field.rank(&stacked, k * b) == (n + 1) * c,
            "output transfer stacked rank failed"
        );
    }

    let free = if free_req {
        ensure!(k == 3, "output transfer free flag requires k == 3");
        ensure!(
            check_free_word(k_field, &mats, b, c),
            "output transfer binary injectivity check failed"
        );
        true
    } else {
        false
    };

    Ok((
        TransferStats { k, c, y, n, free },
        all_families,
        old,
    ))
}

fn apply_order(t: &TensorF2, g: &[u32], order: &[u8]) -> Result<(TensorF2, Vec<u32>)> {
    let a = t.dims[0];
    ensure!(order.len() == a, "output transfer order length mismatch");
    let mut seen = vec![false; a];
    for &x in order {
        let xi = usize::from(x);
        ensure!(xi < a && !seen[xi], "output transfer invalid order permutation");
        seen[xi] = true;
    }
    let rows: Vec<u32> = order.iter().map(|&x| 1u32 << x).collect();
    let t_ord = t.map(0, &rows);
    let g_ord: Vec<u32> = g
        .iter()
        .map(|&v| {
            let mut nv = 0u32;
            for (i, &x) in order.iter().enumerate() {
                if (v >> x) & 1 != 0 {
                    nv |= 1u32 << i;
                }
            }
            nv
        })
        .collect();
    Ok((t_ord, bbase_desc(&g_ord)))
}

/// Restrict first input mode of `t` to `G^perp` using canonical descending-pivot basis.
pub fn project_a(t: &TensorF2, g: &[u32]) -> TensorF2 {
    let ann = bnull_desc(g, t.dims[0]);
    if ann.is_empty() {
        return TensorF2::zero([0, t.dims[1], t.dims[2]]);
    }
    t.map(0, &ann)
}

/// Union of all nonzero `u32` rows appearing in `t.bits`.
pub fn output_span_basis(t: &TensorF2) -> Vec<u32> {
    bbase_desc(&t.bits)
}

/// Enumerate all canonical RREF `d`-dimensional subspaces of `F_2^s` as basis vectors.
fn for_each_rref_subspace(s: usize, d: usize, mut f: impl FnMut(&[u32])) {
    fn rec(
        s: usize,
        d: usize,
        depth: usize,
        start: usize,
        pivs: &mut [usize],
        free_masks: &mut [u32],
        basis: &mut [u32],
        f: &mut impl FnMut(&[u32]),
    ) {
        if depth == d {
            let mut piv_mask = 0u32;
            for &p in &pivs[..d] {
                piv_mask |= 1u32 << p;
            }
            for i in 0..d {
                let p = pivs[i];
                let above = ((1u32 << s) - 1) & !((1u32 << (p + 1)) - 1);
                free_masks[i] = above & !piv_mask;
            }
            fn assign(
                i: usize,
                d: usize,
                pivs: &[usize],
                free_masks: &[u32],
                basis: &mut [u32],
                f: &mut impl FnMut(&[u32]),
            ) {
                if i == d {
                    f(basis);
                    return;
                }
                let p = pivs[i];
                let fm = free_masks[i];
                let cnt = 1usize << fm.count_ones();
                let mut fpos = [0usize; 16];
                let mut nf = 0usize;
                let mut m = fm;
                while m != 0 {
                    fpos[nf] = m.trailing_zeros() as usize;
                    nf += 1;
                    m &= m - 1;
                }
                for idx in 0..cnt {
                    let mut v = 1u32 << p;
                    let mut bits = idx;
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        v |= 1u32 << fpos[b];
                        bits &= bits - 1;
                    }
                    basis[i] = v;
                    assign(i + 1, d, pivs, free_masks, basis, f);
                }
            }
            assign(0, d, pivs, free_masks, basis, f);
            return;
        }
        let rem = d - depth;
        for p in start..=(s - rem) {
            pivs[depth] = p;
            rec(s, d, depth + 1, p + 1, pivs, free_masks, basis, f);
        }
    }
    if d == 0 {
        f(&[]);
        return;
    }
    if d > s {
        return;
    }
    let mut pivs = vec![0usize; d];
    let mut free_masks = vec![0u32; d];
    let mut basis = vec![0u32; d];
    rec(s, d, 0, 0, &mut pivs, &mut free_masks, &mut basis, &mut f);
}

#[inline]
fn insert_bit(p: &mut [u32; 32], mut x: u32) -> bool {
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        if p[i] == 0 {
            p[i] = x;
            return true;
        }
        x ^= p[i];
    }
    false
}

/// Compute `b_G(j)` for `j in 0..=s_G`: minimum over `j`-subspaces `D <= H_G`
/// of `max(j, rank(A_support(D)), rank(B_support(D)))`.
/// For `s_G > 6`, uses the safe lower bound `b_G(j) >= j` (since `R` is concise on `C`).
pub fn charge_table(t: &TensorF2, h_basis: &[u32]) -> Vec<usize> {
    let s = h_basis.len();
    if s > MAX_CHARGE_S {
        return (0..=s).collect();
    }
    let b = t.dims[1];
    let total = 1usize << s;
    let mut a_sup: Vec<Vec<u32>> = Vec::with_capacity(total);
    let mut b_sup: Vec<Vec<u32>> = Vec::with_capacity(total);
    for x in 0..total {
        let h = lin_u32(h_basis, x as u32);
        let mat = t.contraction(2, h);
        b_sup.push(bbase_desc(&mat));
        a_sup.push(bbase_desc(&btranspose(&mat, b)));
    }
    let mut best = vec![usize::MAX; s + 1];
    best[0] = 0;
    for d in 1..=s {
        for_each_rref_subspace(s, d, |basis| {
            let mut pb = [0u32; 32];
            let mut pa = [0u32; 32];
            let mut rb = 0usize;
            let mut ra = 0usize;
            for &bi in basis {
                for &v in &b_sup[bi as usize] {
                    if insert_bit(&mut pb, v) {
                        rb += 1;
                    }
                }
                for &v in &a_sup[bi as usize] {
                    if insert_bit(&mut pa, v) {
                        ra += 1;
                    }
                }
            }
            let cost = d.max(ra).max(rb);
            if cost < best[d] {
                best[d] = cost;
            }
        });
    }
    best
}

/// All 7 distinct 2-subspaces `{u, v, u ^ v}` inside `{0..8}` (for `internal_three`).
const TRIP_LINES: [(usize, usize, usize); 7] = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 6, 7),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 5, 6),
];

/// Certify every binary 3-subspace of `H_G` requires length `>= target`.
pub fn internal_three(t: &TensorF2, h_basis: &[u32], target: isize) -> bool {
    if target <= 0 {
        return true;
    }
    let target = target as usize;
    let s = h_basis.len();
    if s > MAX_INTERNAL_S {
        return false;
    }
    let b_dim = t.dims[1];
    let total = 1usize << s;
    let mut a_sup: Vec<Vec<u32>> = Vec::with_capacity(total);
    let mut b_sup: Vec<Vec<u32>> = Vec::with_capacity(total);
    for x in 0..total {
        let h = lin_u32(h_basis, x as u32);
        let mat = t.contraction(2, h);
        a_sup.push(bbase_desc(&btranspose(&mat, b_dim)));
        b_sup.push(bbase_desc(&mat));
    }
    let mut ok = true;
    for_each_rref_subspace(s, 3, |basis| {
        if !ok {
            return;
        }
        let (i, j, k) = (basis[0] as usize, basis[1] as usize, basis[2] as usize);
        let mut pa = [0u32; 32];
        let mut pb = [0u32; 32];
        let mut ra = 0usize;
        let mut rb = 0usize;
        for &idx in &[i, j, k] {
            for &v in &a_sup[idx] {
                if insert_bit(&mut pa, v) {
                    ra += 1;
                }
            }
            for &v in &b_sup[idx] {
                if insert_bit(&mut pb, v) {
                    rb += 1;
                }
            }
        }
        if ra.max(rb) >= target {
            return;
        }
        let vs = [0, i, j, i ^ j, k, i ^ k, j ^ k, i ^ j ^ k];
        let mut certified = false;
        for &(x, y, z) in &TRIP_LINES {
            let (u, v, h) = (vs[x], vs[y], vs[z]);
            if a_sup[u].len() + a_sup[v].len() + a_sup[h].len() > 2 * (target - 1) {
                certified = true;
                break;
            }
            let mut p_au = [0u32; 32];
            let mut p_bu = [0u32; 32];
            let mut ap = 0usize;
            let mut bp = 0usize;
            for &idx in &[u, v] {
                for &w in &a_sup[idx] {
                    if insert_bit(&mut p_au, w) {
                        ap += 1;
                    }
                }
                for &w in &b_sup[idx] {
                    if insert_bit(&mut p_bu, w) {
                        bp += 1;
                    }
                }
            }
            let bound_a = ra.saturating_sub(ap).saturating_add(bp);
            let bound_b = rb.saturating_sub(bp).saturating_add(ap);
            if bound_a.max(bound_b) >= target {
                certified = true;
                break;
            }
        }
        if !certified {
            ok = false;
        }
    });
    ok
}

/// Binary `(A_support, B_support)` basis pair of the contraction subspace `H`.
pub fn full_support(t: &TensorF2, h_basis: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut a_all = Vec::new();
    let mut b_all = Vec::new();
    let b = t.dims[1];
    for &h in h_basis {
        let mat = t.contraction(2, h);
        a_all.extend(btranspose(&mat, b));
        b_all.extend(mat);
    }
    (bbase_desc(&a_all), bbase_desc(&b_all))
}

/// Partition nonzero binary labels `u in 1..(1 << a)` by ratio tuple
/// `(m_1(u)/m_0(u), ..., m_{k-1}(u)/m_0(u))`, returning canonical bases `G`
/// in order of first appearance.
pub fn fibre_bases(k_field: &FastField, masks: &[Vec<u32>]) -> Result<Vec<Vec<u32>>> {
    let a = masks[0].len();
    let k = masks.len();
    let mut groups: HashMap<[u32; 2], usize> = HashMap::new();
    let mut lists: Vec<Vec<u32>> = Vec::new();
    let total = 1u32 << a;
    for u in 1..total {
        let lv = kval(&masks[0], u);
        let il = k_field.inv(lv).context("output transfer zero L evaluation")?;
        let mut key = [0u32; 2];
        for j in 1..k {
            key[j - 1] = k_field.mul(il, kval(&masks[j], u));
        }
        if let Some(&idx) = groups.get(&key) {
            lists[idx].push(u);
        } else {
            let idx = lists.len();
            groups.insert(key, idx);
            lists.push(vec![u]);
        }
    }
    ensure!(lists.len() <= MAX_FIBRES, "output transfer too many fibres");
    Ok(lists.into_iter().map(|g| bbase_desc(&g)).collect())
}

fn verify_child_ref(
    side_tensor: &TensorF2,
    g: &[u32],
    cref: &Option<ChildRef>,
    children: &[Step],
    used: &mut [bool],
    depth: usize,
    check: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<(TensorF2, TensorF2, Vec<u32>, usize)> {
    let (t_ord, g_ord) = if let Some(cr) = cref {
        if let Some(order) = &cr.order {
            apply_order(side_tensor, g, order)?
        } else {
            (side_tensor.clone(), g.to_vec())
        }
    } else {
        (side_tensor.clone(), g.to_vec())
    };
    let p_g = project_a(&t_ord, &g_ord);
    let c = side_tensor.dims[2];
    let h_g = if p_g.dims[0] == 0 {
        (0..c).map(|i| 1u32 << i).collect()
    } else {
        bnull_desc(&output_span_basis(&p_g), c)
    };
    let mut l_g = if p_g.dims[0] == 0 {
        0
    } else {
        p_g.ranks().into_iter().max().unwrap_or(0)
    };
    if let Some(cr) = cref {
        let lg = usize::from(cr.l_g);
        ensure!(lg >= 1, "output transfer child lower bound must be >= 1");
        let idx = usize::from(cr.child_idx);
        ensure!(idx < children.len(), "output transfer child index out of range");
        ensure!(p_g.dims[0] > 0, "output transfer child on empty projection");
        check(&p_g, lg - 1, &children[idx], depth + 1)?;
        used[idx] = true;
        if lg > l_g {
            l_g = lg;
        }
    }
    Ok((t_ord, p_g, h_g, l_g))
}

/// 256-bit row vector used for exact output-contraction basis elimination over
/// rectangles with `m * n_col <= 256` (guaranteed since `a <= 11, b <= 14`).
#[derive(Clone, Copy, Eq, PartialEq)]
struct Bits256([u64; 4]);

impl Bits256 {
    const ZERO: Self = Self([0; 4]);

    #[inline]
    fn set(&mut self, bit: usize) {
        self.0[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline]
    fn get(&self, bit: usize) -> bool {
        (self.0[bit >> 6] >> (bit & 63)) & 1 != 0
    }

    #[inline]
    fn xor_assign(&mut self, rhs: &Self) {
        for i in 0..4 {
            self.0[i] ^= rhs.0[i];
        }
    }

    fn leading_bit(&self) -> Option<usize> {
        for w in (0..4).rev() {
            if self.0[w] != 0 {
                return Some(w * 64 + (63 - self.0[w].leading_zeros() as usize));
            }
        }
        None
    }
}

fn rect_basis_256(a_rect: &[u32], m: usize, n_col: usize, c: usize) -> Vec<Vec<u32>> {
    let n_bits = m * n_col;
    debug_assert!(n_bits <= 256);
    let mut pivs: Vec<(usize, Bits256)> = Vec::new();
    for o in 0..c {
        let mut v = Bits256::ZERO;
        for (idx, &word) in a_rect.iter().enumerate() {
            if (word >> o) & 1 != 0 {
                v.set(idx);
            }
        }
        while let Some(jb) = v.leading_bit() {
            if let Some(pos) = pivs.iter().position(|&(p, _)| p == jb) {
                v.xor_assign(&pivs[pos].1);
            } else {
                let pos = pivs.partition_point(|&(p, _)| p < jb);
                pivs.insert(pos, (jb, v));
                break;
            }
        }
    }
    let len = pivs.len();
    for i in 0..len {
        let (jb, pj) = pivs[i];
        for other in &mut pivs[i + 1..] {
            if other.1.get(jb) {
                other.1.xor_assign(&pj);
            }
        }
    }
    pivs.into_iter()
        .map(|(_, bvec)| {
            let mut mat = vec![0u32; m];
            for r in 0..m {
                let mut row = 0u32;
                for col in 0..n_col {
                    if bvec.get(r * n_col + col) {
                        row |= 1u32 << col;
                    }
                }
                mat[r] = row;
            }
            mat
        })
        .collect()
}

fn residual_code_ok(
    t: &TensorF2,
    pairs: &[(&[u32], &[u32]); 4],
    r: usize,
    cache: &mut HashMap<(Vec<u32>, Vec<u32>), Vec<u32>>,
) -> bool {
    let [a, b, c] = t.dims;
    let mut found: Vec<u32> = Vec::new();
    for mask in 0..16u8 {
        let mut ga_raw = Vec::with_capacity(12);
        let mut gb_raw = Vec::with_capacity(12);
        for (i, &(sa, sb)) in pairs.iter().enumerate() {
            if (mask >> i) & 1 != 0 {
                ga_raw.extend_from_slice(sa);
            } else {
                gb_raw.extend_from_slice(sb);
            }
        }
        let ga = bbase_desc(&ga_raw);
        let gb = bbase_desc(&gb_raw);
        let key = (ga, gb);
        let retained = cache.entry(key).or_insert_with_key(|(ga, gb)| {
            let m = a - ga.len();
            let n_col = b - gb.len();
            if m < 3 || n_col < 3 {
                return Vec::new();
            }
            let ann_a = bnull_desc(ga, a);
            let ann_b = bnull_desc(gb, b);
            let mut a_rect = Vec::with_capacity(m * n_col);
            for &xa in &ann_a {
                for &yb in &ann_b {
                    let mut val = 0u32;
                    for ia in ones(xa) {
                        let row = &t.bits[ia * b..(ia + 1) * b];
                        for ib in ones(yb) {
                            val ^= row[ib];
                        }
                    }
                    a_rect.push(val);
                }
            }
            let basis = rect_basis_256(&a_rect, m, n_col, c);
            if basis.is_empty() || basis.len() > MAX_RECT_BASIS {
                return Vec::new();
            }
            let mut cur = vec![0u32; m];
            let mut prev = 0u32;
            let total = 1u32 << basis.len();
            for step in 1..total {
                let gray = step ^ (step >> 1);
                let bit = (gray ^ prev).trailing_zeros() as usize;
                prev = gray;
                let src = &basis[bit];
                for (d, &s) in cur.iter_mut().zip(src) {
                    *d ^= s;
                }
                if rank(cur.iter().copied()) < 3 {
                    return Vec::new();
                }
            }
            bbase_desc(&a_rect)
        });
        found.extend_from_slice(retained);
    }
    let d0 = rank(found);
    let n_rem = r as isize - 12;
    if n_rem < 0 {
        return true;
    }
    let n_rem = n_rem as u32;
    if n_rem >= 120 {
        return false;
    }
    let Some(lhs) = (1u128 << d0).checked_mul(u128::from(n_rem) + 1) else {
        return true;
    };
    let rhs = 1u128 << n_rem;
    lhs > rhs
}

/// Core zero-trust verifier for `Step::OutputTransfer`.
pub fn verify(
    t: &TensorF2,
    r: usize,
    w: &Witness,
    depth: usize,
    check: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<()> {
    let order = check_perm(w.perm)?;
    ensure!(w.children.len() <= MAX_CHILDREN, "output transfer too many children");
    let r_tensor = t.permute(order);
    let [a, b, c] = r_tensor.dims;
    let k_field = FastField::new(w.degree, w.poly)?;
    let (st, families, _) =
        verify_transfer_premises(&r_tensor, &k_field, &w.masks, &w.transfers, w.free)?;
    let mut used = vec![false; w.children.len()];

    match &w.mode {
        Mode::RuleB { coupled } => {
            let (d_lo, e_hi) = st.bounds_at(r);
            if d_lo > e_hi {
                ensure!(coupled.is_none() && w.children.is_empty(), "output transfer unexpected coupled data");
                return Ok(());
            }
            let Some(records) = coupled else {
                bail!("output transfer Rule B bound does not exclude cap {r}");
            };
            ensure!(
                d_lo == e_hi && d_lo > 0,
                "output transfer coupled substitution requires forced d == e > 0"
            );
            let fibres = fibre_bases(&k_field, &w.masks)?;
            let mut active: Vec<Vec<u32>> = Vec::new();
            for g in fibres {
                let p_g = project_a(&r_tensor, &g);
                let h_len = if p_g.dims[0] == 0 {
                    c
                } else {
                    c - rank(output_span_basis(&p_g))
                };
                if h_len > 0 {
                    active.push(g);
                }
            }
            ensure!(
                records.len() == active.len(),
                "output transfer coupled fibre count mismatch"
            );
            let mut sum_cap = 0usize;
            let mut empty_feasible = false;
            for (g, cref) in active.iter().zip(records) {
                let (t_ord, _, h_g, l_g) =
                    verify_child_ref(&r_tensor, g, cref, &w.children, &mut used, depth, check)?;
                let s_g = h_g.len();
                let costs = charge_table(&t_ord, &h_g);
                let mut best_j: Option<usize> = None;
                for (j, &cost) in costs.iter().enumerate() {
                    if cost == usize::MAX {
                        continue;
                    }
                    let lhs = cost.checked_add(l_g).and_then(|v| v.checked_add(s_g));
                    let rhs = r.checked_add(j);
                    if let (Some(lhs), Some(rhs)) = (lhs, rhs)
                        && lhs <= rhs
                    {
                        best_j = Some(j);
                    }
                }
                match best_j {
                    Some(j) => {
                        sum_cap = sum_cap.checked_add(j).context("output transfer sum overflow")?;
                    }
                    None => {
                        empty_feasible = true;
                    }
                }
            }
            ensure!(
                used.iter().all(|&u| u),
                "output transfer unreferenced child proof"
            );
            ensure!(
                empty_feasible || (sum_cap as isize) < d_lo,
                "output transfer coupled occupancy bound does not exclude cap {r}"
            );
            Ok(())
        }
        Mode::RuleBC {
            pts: pt_refs,
            planes_left: pl_refs,
            planes_right: pr_refs,
        } => {
            // C1 checks.
            ensure!(
                st.k == 3 && st.free && st.y == 6 && st.n == 2,
                "output transfer C1 parameter mismatch"
            );
            ensure!(
                a <= MAX_MODE1_A && b <= MAX_MODE1_B && c <= MAX_MODE1_C,
                "output transfer C1 shape out of bounds"
            );
            let c_i = c as i64;
            let r_i = r as i64;
            ensure!(
                3 * (c_i + 6) - 2 * r_i >= 5 && r_i <= c_i + 11 && r_i < 2 * c_i + 3,
                "output transfer C1 cap inequality failed"
            );
            ensure!(
                k_field.rank(&families[0], b) == 3,
                "output transfer C1 dim(X) != 3"
            );
            let mut combined = Vec::with_capacity(families[0].len() * 3);
            for fam in &families {
                combined.extend_from_slice(fam);
            }
            ensure!(
                k_field.rank(&combined, b) == 9,
                "output transfer C1 dim(X + F1 X + F2 X) != 9"
            );

            // Basis of X (3 vectors in K^b).
            let mut basis: Vec<Vec<u32>> = Vec::with_capacity(3);
            let mut pivs: Vec<(usize, Vec<u32>)> = Vec::with_capacity(3);
            for v in &families[0] {
                let mut cand = v.clone();
                if k_field.insert_pivot(&mut pivs, &mut cand, b) {
                    basis.push(v.clone());
                    if basis.len() == 3 {
                        break;
                    }
                }
            }
            ensure!(basis.len() == 3, "output transfer C1 basis extraction failed");
            let mut hm: Vec<[u32; 3]> = Vec::with_capacity(3 * c);
            for v in &families[0] {
                let sol = k_field
                    .solve(&basis, v)
                    .context("output transfer C1 coordinate solve failed")?;
                hm.push([sol[0], sol[1], sol[2]]);
            }

            // C2: enumerate all nonzero binary h in F_2^c, classify rank-1 and rank-2 H(h).
            let mut pts: BTreeSet<[u32; 3]> = BTreeSet::new();
            let mut lines: BTreeSet<[u32; 3]> = BTreeSet::new();
            let mut tests: BTreeMap<u32, ([u32; 3], [u32; 3], Vec<u32>, Vec<u32>)> = BTreeMap::new();
            let mut right: BTreeMap<[u32; 3], Vec<u32>> = BTreeMap::new();
            for h in 1..(1u32 << c) {
                let mut d_mat = [[0u32; 3]; 3];
                for o in ones(h) {
                    for j in 0..3 {
                        let row = &hm[j * c + o];
                        for m in 0..3 {
                            d_mat[j][m] ^= row[m];
                        }
                    }
                }
                match k_field.rank_3x3(&d_mat) {
                    1 => {
                        let col_vec = (0..3)
                            .map(|m| [d_mat[0][m], d_mat[1][m], d_mat[2][m]])
                            .find(|v| *v != [0; 3])
                            .context("output transfer C2 missing rank-1 col")?;
                        let row_vec = d_mat
                            .iter()
                            .copied()
                            .find(|v| *v != [0; 3])
                            .context("output transfer C2 missing rank-1 row")?;
                        let p = k_field
                            .projective3(col_vec)
                            .context("output transfer C2 col projective")?;
                        let tv = k_field
                            .projective3(row_vec)
                            .context("output transfer C2 row projective")?;
                        let (sa, sb) = full_support(&r_tensor, &[h]);
                        ensure!(
                            sa.len() == 3 && sb.len() == 3,
                            "output transfer C2 rank-1 support dim != 3"
                        );
                        if let Some(prev) = right.get(&tv) {
                            ensure!(prev == &sb, "output transfer C2 B_h depends on more than t");
                        } else {
                            right.insert(tv, sb.clone());
                        }
                        pts.insert(p);
                        tests.insert(h, (p, tv, sa, sb));
                    }
                    2 => {
                        let cols: Vec<Vec<u32>> = (0..3)
                            .map(|m| vec![d_mat[0][m], d_mat[1][m], d_mat[2][m]])
                            .collect();
                        let ns = k_field.nullspace(&cols, 3);
                        ensure!(ns.len() == 1, "output transfer C2 rank-2 nullspace dim != 1");
                        let normal = k_field
                            .projective3([ns[0][0], ns[0][1], ns[0][2]])
                            .context("output transfer C2 line normal")?;
                        lines.insert(normal);
                    }
                    _ => {}
                }
            }
            let pts_vec: Vec<[u32; 3]> = pts.iter().copied().collect();
            for i in 0..pts_vec.len() {
                for j in (i + 1)..pts_vec.len() {
                    if let Some(n) = k_field.plane_normal(pts_vec[i], pts_vec[j]) {
                        lines.insert(n);
                    }
                }
            }
            ensure!(
                !pts.is_empty() && pts.len() <= MAX_POINTS && lines.len() <= MAX_LINES,
                "output transfer C2 point/line count out of bounds"
            );

            // Projective evaluation classes of all nonzero binary a in F_2^a.
            let mut ev: BTreeMap<[u32; 3], Vec<u32>> = BTreeMap::new();
            for x in 1..(1u32 << a) {
                let raw = [
                    kval(&w.masks[0], x),
                    kval(&w.masks[1], x),
                    kval(&w.masks[2], x),
                ];
                let p = k_field
                    .projective3(raw)
                    .context("output transfer C2 zero evaluation")?;
                ev.entry(p).or_default().push(x);
            }
            for (p, vs) in &ev {
                if !pts.contains(p) {
                    ensure!(
                        rank(vs.iter().copied()) <= 1,
                        "output transfer C2 unlisted class has binary span > 1"
                    );
                }
            }
            let mut point_g: BTreeMap<[u32; 3], Vec<u32>> = BTreeMap::new();
            for &p in &pts {
                let vs = ev
                    .get(&p)
                    .context("output transfer C2 listed point has no binary labels")?;
                point_g.insert(p, bbase_desc(vs));
            }
            for (p, _, sa, _) in tests.values() {
                ensure!(
                    &point_g[p] == sa,
                    "output transfer C2 A_h != span(class(p))"
                );
            }

            // Point projections on both sides.
            let flip = r_tensor.permute([1, 0, 2]);
            let expected_pts = point_g.len() + right.len();
            ensure!(
                pt_refs.len() == expected_pts,
                "output transfer C2 point projection count mismatch"
            );
            let mut pt_iter = pt_refs.iter();
            for (side_tensor, groups) in [(&r_tensor, &point_g), (&flip, &right)] {
                for g in groups.values() {
                    let cref = pt_iter.next().unwrap();
                    let (t_ord, _, h_g, l_g) =
                        verify_child_ref(side_tensor, g, cref, &w.children, &mut used, depth, check)?;
                    let s_g = h_g.len();
                    let costs = charge_table(&t_ord, &h_g);
                    let mut any_opt = false;
                    for (j, &cost) in costs.iter().enumerate() {
                        if cost == usize::MAX {
                            continue;
                        }
                        let lhs = cost.checked_add(l_g).and_then(|v| v.checked_add(s_g));
                        let rhs = r.checked_add(j);
                        if let (Some(lhs), Some(rhs)) = (lhs, rhs)
                            && lhs <= rhs
                        {
                            any_opt = true;
                            let t_ub = (r + j) - (l_g + s_g);
                            ensure!(
                                j <= 1 && t_ub <= 3 && (t_ub != 3 || j == 1),
                                "output transfer C2 point occupancy violation"
                            );
                        }
                    }
                    ensure!(any_opt, "output transfer C2 point projection infeasible");
                }
            }

            // Plane / two-space projections on left side.
            ensure!(
                pl_refs.len() == lines.len(),
                "output transfer C2 left plane count mismatch"
            );
            for (normal, cref) in lines.iter().zip(pl_refs) {
                let mut g_raw = Vec::new();
                for (p, vs) in &ev {
                    if k_field.dot(normal, p) == 0 {
                        g_raw.extend_from_slice(vs);
                    }
                }
                let g = bbase_desc(&g_raw);
                let (t_ord, _, h_g, l_g) =
                    verify_child_ref(&r_tensor, &g, cref, &w.children, &mut used, depth, check)?;
                let s_g = h_g.len();
                let target = r as isize - l_g as isize - s_g as isize + 4;
                if s_g >= 3 {
                    ensure!(
                        internal_three(&t_ord, &h_g, target),
                        "output transfer C2 left plane 3-subspace capacity failed"
                    );
                }
                let max_d = s_g.min(2) as isize;
                ensure!(
                    r as isize - l_g as isize - s_g as isize + max_d <= 7,
                    "output transfer C2 left plane occupancy exceeds 7"
                );
                ensure!(
                    s_g <= MAX_PLANE_H_DIM,
                    "output transfer C2 left plane H_G too large"
                );
                for x in 1..(1u32 << s_g) {
                    let h = lin_u32(&h_g, x);
                    if !tests.contains_key(&h) {
                        ensure!(
                            full_support(&t_ord, &[h]).0.len() >= 6,
                            "output transfer C2 non-list plane test has rank < 6"
                        );
                    }
                }
                let on_line: Vec<[u32; 3]> = pts
                    .iter()
                    .copied()
                    .filter(|p| k_field.dot(normal, p) == 0)
                    .collect();
                for i in 0..on_line.len() {
                    for j in (i + 1)..on_line.len() {
                        let mut union = point_g[&on_line[i]].clone();
                        union.extend_from_slice(&point_g[&on_line[j]]);
                        ensure!(
                            rank(union) >= 6,
                            "output transfer C2 combined point support < 6"
                        );
                    }
                }
            }

            // Plane / two-space projections on right side.
            let mut right_lines: BTreeSet<[u32; 3]> = BTreeSet::new();
            let right_pts: Vec<[u32; 3]> = right.keys().copied().collect();
            for i in 0..right_pts.len() {
                for j in (i + 1)..right_pts.len() {
                    if let Some(n) = k_field.plane_normal(right_pts[i], right_pts[j]) {
                        right_lines.insert(n);
                    }
                }
            }
            ensure!(
                pr_refs.len() == right_lines.len(),
                "output transfer C2 right plane count mismatch"
            );
            for (normal, cref) in right_lines.iter().zip(pr_refs) {
                let mut g_raw = Vec::new();
                for (tp, sb) in &right {
                    if k_field.dot(normal, tp) == 0 {
                        g_raw.extend_from_slice(sb);
                    }
                }
                let g = bbase_desc(&g_raw);
                let (t_ord, _, h_g, l_g) =
                    verify_child_ref(&flip, &g, cref, &w.children, &mut used, depth, check)?;
                let s_g = h_g.len();
                let target = r as isize - l_g as isize - s_g as isize + 4;
                if s_g >= 3 {
                    ensure!(
                        internal_three(&t_ord, &h_g, target),
                        "output transfer C2 right plane 3-subspace capacity failed"
                    );
                }
                let max_d = s_g.min(2) as isize;
                ensure!(
                    r as isize - l_g as isize - s_g as isize + max_d <= 7,
                    "output transfer C2 right plane occupancy exceeds 7"
                );
            }

            ensure!(
                used.iter().all(|&u| u),
                "output transfer unreferenced child proof"
            );

            // C4: quadruples of rank-1 tests with every triple independent on both sides.
            let keys: Vec<u32> = tests.keys().copied().collect();
            let mut triples: HashSet<(u32, u32, u32)> = HashSet::new();
            for i in 0..keys.len() {
                let t1 = &tests[&keys[i]];
                for j in (i + 1)..keys.len() {
                    let t2 = &tests[&keys[j]];
                    for l in (j + 1)..keys.len() {
                        let t3 = &tests[&keys[l]];
                        let pm = [t1.0, t2.0, t3.0];
                        let tm = [t1.1, t2.1, t3.1];
                        if k_field.rank_3x3(&pm) == 3 && k_field.rank_3x3(&tm) == 3 {
                            triples.insert((keys[i], keys[j], keys[l]));
                        }
                    }
                }
            }
            let mut rect_cache: HashMap<(Vec<u32>, Vec<u32>), Vec<u32>> = HashMap::new();
            let mut sorted_triples: Vec<(u32, u32, u32)> = triples.iter().copied().collect();
            sorted_triples.sort_unstable();
            for (h1, h2, h3) in sorted_triples {
                let start_idx = keys.partition_point(|&h| h <= h3);
                for &h4 in &keys[start_idx..] {
                    if !triples.contains(&(h1, h2, h4))
                        || !triples.contains(&(h1, h3, h4))
                        || !triples.contains(&(h2, h3, h4))
                    {
                        continue;
                    }
                    let t1 = &tests[&h1];
                    let t2 = &tests[&h2];
                    let t3 = &tests[&h3];
                    let t4 = &tests[&h4];
                    let pairs = [
                        (t1.2.as_slice(), t1.3.as_slice()),
                        (t2.2.as_slice(), t2.3.as_slice()),
                        (t3.2.as_slice(), t3.3.as_slice()),
                        (t4.2.as_slice(), t4.3.as_slice()),
                    ];
                    ensure!(
                        residual_code_ok(&r_tensor, &pairs, r, &mut rect_cache),
                        "output transfer C4 residual Hamming bound failed"
                    );
                }
            }
            Ok(())
        }
    }
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = b
        .split_at_checked(n)
        .context("truncated output transfer metadata")?;
    *b = tail;
    Ok(head)
}

fn take_u16(b: &mut &[u8]) -> Result<u16> {
    Ok(u16::from_le_bytes(take(b, 2)?.try_into().unwrap()))
}

fn pack_child_refs(
    refs: &[Option<ChildRef>],
    num_children: usize,
    out: &mut Vec<u8>,
) -> Result<()> {
    for cref in refs {
        match cref {
            None => out.push(0),
            Some(cr) => {
                ensure!(cr.l_g >= 1, "output transfer child l_g must be >= 1");
                ensure!(
                    usize::from(cr.child_idx) < num_children,
                    "output transfer child_idx out of range"
                );
                out.push(1);
                out.extend_from_slice(&cr.l_g.to_le_bytes());
                out.extend_from_slice(&cr.child_idx.to_le_bytes());
                match &cr.order {
                    None => out.push(0),
                    Some(ord) => {
                        ensure!(
                            !ord.is_empty() && ord.len() <= 32,
                            "output transfer order length out of bounds"
                        );
                        out.push(ord.len() as u8);
                        out.extend_from_slice(ord);
                    }
                }
            }
        }
        ensure!(out.len() <= MAX_BYTES, "output transfer metadata exceeds limit");
    }
    Ok(())
}

fn unpack_child_refs(
    buf: &mut &[u8],
    count: usize,
    num_children: usize,
) -> Result<Vec<Option<ChildRef>>> {
    let mut out = Vec::with_capacity(count.min(256));
    for _ in 0..count {
        match take(buf, 1)?[0] {
            0 => out.push(None),
            1 => {
                let l_g = take_u16(buf)?;
                let child_idx = take_u16(buf)?;
                ensure!(l_g >= 1, "output transfer child l_g must be >= 1");
                ensure!(
                    usize::from(child_idx) < num_children,
                    "output transfer child_idx out of range"
                );
                let ord_len = take(buf, 1)?[0] as usize;
                let order = if ord_len == 0 {
                    None
                } else {
                    ensure!(ord_len <= 32, "output transfer order length out of bounds");
                    Some(take(buf, ord_len)?.to_vec())
                };
                out.push(Some(ChildRef {
                    l_g,
                    child_idx,
                    order,
                }));
            }
            _ => bail!("output transfer invalid child ref tag"),
        }
    }
    Ok(out)
}

impl Witness {
    pub fn pack_meta(&self) -> Result<Vec<u8>> {
        let _ = perm_index(self.perm)?;
        ensure!(
            is_irreducible_poly(self.degree, self.poly),
            "output transfer invalid polynomial"
        );
        let k = self.masks.len();
        ensure!(k == 2 || k == 3, "output transfer mask count must be 2 or 3");
        let a = self.masks[0].len();
        ensure!((1..=MAX_AXIS_DIM).contains(&a), "output transfer a bound");
        let limit = 1u32 << self.degree;
        for m in &self.masks {
            check_elem_vec(m, a, limit, "mask")?;
        }
        ensure!(
            self.transfers.len() <= MAX_TRANSFERS,
            "output transfer too many transfers"
        );
        for tr in &self.transfers {
            ensure!(tr.len() == k, "output transfer tuple size mismatch");
            for m in tr {
                check_elem_vec(m, a, limit, "transfer mask")?;
            }
        }
        ensure!(
            self.children.len() <= MAX_CHILDREN,
            "output transfer too many children"
        );

        let num_children = self.children.len();
        let width = if self.degree <= 8 { 1usize } else { 2usize };
        let mut out = Vec::new();
        out.push(WIRE_VERSION);
        out.push(self.degree);
        out.extend_from_slice(&self.poly.to_le_bytes());
        out.push(k as u8);
        out.push(a as u8);
        let push_elem = |buf: &mut Vec<u8>, v: u32| {
            if width == 1 {
                buf.push(v as u8);
            } else {
                buf.extend_from_slice(&(v as u16).to_le_bytes());
            }
        };
        for m in &self.masks {
            for &v in m {
                push_elem(&mut out, v);
            }
        }
        out.push(self.transfers.len() as u8);
        for tr in &self.transfers {
            for m in tr {
                for &v in m {
                    push_elem(&mut out, v);
                }
            }
        }
        out.push(u8::from(self.free));
        out.extend_from_slice(&(num_children as u16).to_le_bytes());
        match &self.mode {
            Mode::RuleB { coupled } => {
                out.push(0);
                match coupled {
                    None => out.push(0),
                    Some(refs) => {
                        ensure!(refs.len() <= MAX_FIBRES, "output transfer too many fibres");
                        out.push(1);
                        out.extend_from_slice(&(refs.len() as u16).to_le_bytes());
                        pack_child_refs(refs, num_children, &mut out)?;
                    }
                }
            }
            Mode::RuleBC {
                pts,
                planes_left,
                planes_right,
            } => {
                ensure!(
                    pts.len() <= MAX_CHILDREN
                        && planes_left.len() <= MAX_LINES
                        && planes_right.len() <= MAX_LINES * 4,
                    "output transfer RuleBC ref count out of bounds"
                );
                out.push(1);
                out.extend_from_slice(&(pts.len() as u16).to_le_bytes());
                pack_child_refs(pts, num_children, &mut out)?;
                out.extend_from_slice(&(planes_left.len() as u16).to_le_bytes());
                pack_child_refs(planes_left, num_children, &mut out)?;
                out.extend_from_slice(&(planes_right.len() as u16).to_le_bytes());
                pack_child_refs(planes_right, num_children, &mut out)?;
            }
        }
        ensure!(out.len() <= MAX_BYTES, "output transfer metadata exceeds limit");
        Ok(out)
    }

    pub fn unpack_meta(perm: [u8; 3], mut buf: &[u8]) -> Result<(WitnessMeta, usize)> {
        let _ = perm_index(perm)?;
        ensure!(buf.len() <= MAX_BYTES, "oversized output transfer metadata");
        let version = take(&mut buf, 1)?[0];
        ensure!(version == WIRE_VERSION, "output transfer wire version");
        let degree = take(&mut buf, 1)?[0];
        let poly = u32::from_le_bytes(take(&mut buf, 4)?.try_into().unwrap());
        ensure!(
            is_irreducible_poly(degree, poly),
            "output transfer invalid polynomial"
        );
        let k = take(&mut buf, 1)?[0] as usize;
        let a = take(&mut buf, 1)?[0] as usize;
        ensure!(
            (k == 2 || k == 3) && (1..=MAX_AXIS_DIM).contains(&a),
            "output transfer header bounds"
        );
        let width = if degree <= 8 { 1usize } else { 2usize };
        let limit = 1u32 << degree;
        let take_vec = |src: &mut &[u8], len: usize| -> Result<Vec<u32>> {
            let mut v = Vec::with_capacity(len);
            for _ in 0..len {
                let x = if width == 1 {
                    u32::from(take(src, 1)?[0])
                } else {
                    u32::from(u16::from_le_bytes(take(src, 2)?.try_into().unwrap()))
                };
                ensure!(x < limit, "output transfer element out of field");
                v.push(x);
            }
            Ok(v)
        };
        let mut masks = Vec::with_capacity(k);
        for _ in 0..k {
            masks.push(take_vec(&mut buf, a)?);
        }
        let n_transfers = take(&mut buf, 1)?[0] as usize;
        ensure!(
            n_transfers <= MAX_TRANSFERS,
            "output transfer too many transfers"
        );
        let mut transfers = Vec::with_capacity(n_transfers);
        for _ in 0..n_transfers {
            let mut tr = Vec::with_capacity(k);
            for _ in 0..k {
                tr.push(take_vec(&mut buf, a)?);
            }
            transfers.push(tr);
        }
        let free_byte = take(&mut buf, 1)?[0];
        ensure!(free_byte <= 1, "output transfer invalid free flag");
        let free = free_byte == 1;
        let num_children = take_u16(&mut buf)? as usize;
        ensure!(
            num_children <= MAX_CHILDREN,
            "output transfer too many children"
        );
        let mode = match take(&mut buf, 1)?[0] {
            0 => match take(&mut buf, 1)?[0] {
                0 => Mode::RuleB { coupled: None },
                1 => {
                    let n_fibres = take_u16(&mut buf)? as usize;
                    ensure!(n_fibres <= MAX_FIBRES, "output transfer too many fibres");
                    let refs = unpack_child_refs(&mut buf, n_fibres, num_children)?;
                    Mode::RuleB {
                        coupled: Some(refs),
                    }
                }
                _ => bail!("output transfer invalid coupled flag"),
            },
            1 => {
                let n_pts = take_u16(&mut buf)? as usize;
                ensure!(n_pts <= MAX_CHILDREN, "output transfer too many point refs");
                let pts = unpack_child_refs(&mut buf, n_pts, num_children)?;
                let n_pl = take_u16(&mut buf)? as usize;
                ensure!(n_pl <= MAX_LINES, "output transfer too many left plane refs");
                let planes_left = unpack_child_refs(&mut buf, n_pl, num_children)?;
                let n_pr = take_u16(&mut buf)? as usize;
                ensure!(
                    n_pr <= MAX_LINES * 4,
                    "output transfer too many right plane refs"
                );
                let planes_right = unpack_child_refs(&mut buf, n_pr, num_children)?;
                Mode::RuleBC {
                    pts,
                    planes_left,
                    planes_right,
                }
            }
            _ => bail!("output transfer invalid mode tag"),
        };
        ensure!(buf.is_empty(), "trailing output transfer metadata");
        Ok((
            WitnessMeta {
                perm,
                degree,
                poly,
                masks,
                transfers,
                free,
                mode,
            },
            num_children,
        ))
    }
}
