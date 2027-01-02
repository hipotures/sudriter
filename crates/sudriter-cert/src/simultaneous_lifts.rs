//! Zero-trust verifier and wire codec for `SimultaneousLifts` (SDT v2 opcode 37).
//!
//! Universal Astra Rule A ("Two ranks of simultaneous lifts") over any binary
//! tensor `T : A x B -> C` (with an arbitrary axis permutation `perm`):
//! - Auxiliary field `K = F_2[t] / (poly)` with `poly` monic, constant term 1,
//!   and irreducible over `F_2` of degree `1 <= deg <= MAX_DEG`.
//! - Masks `L, P, Q, Z_1..Z_l` in `A_K` with `F_2`-linearly independent `L`
//!   coordinates (so `a_i(L) != 0` for every nonzero binary label `a_i`).
//! - Subspace basis `Y` of dimension `m` in `B_K` such that `T_L, T_P, T_Q`
//!   vanish on `Y` and `y -> (T_{e_i} y)_i` is injective on `Y`.
//! - Lift maps `X_j : Y -> B_K` satisfying `T_L X_j = T_{Z_j}|_Y`.
//! - Exact `K`-ranks `g` and `g'` computed modulo `V_j = T_{Z_j} Y` and
//!   `V = sum_j V_j` respectively, plus optional ratio-class separation check
//!   over `(a_i(P)/a_i(L), a_i(Q)/a_i(L))`.
//! - Certifies `tensorRank_2(T) >= d + m + min h > cap` over all integers
//!   `0 <= h <= 2m`, `0 <= p <= min(m, 2h)`, `0 <= q <= min(h, 2p)`, `p <= 2q`,
//!   `g <= q + l*(2h - p)`, `g' <= h + l*p`, and `(sep && p < m) => q < 2p`.
use crate::{TensorF2, ones, rank};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;

pub const MAX_BYTES: usize = 65_536;
pub const MAX_DEG: u8 = 16;
pub const MAX_A: usize = 16;
pub const MAX_B: usize = 32;
pub const MAX_M: usize = 32;
pub const MAX_LIFTS: usize = 32;
const WIRE_VERSION: u8 = 1;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lift {
    pub z: Vec<u32>,
    pub x: Vec<Vec<u32>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub degree: u8,
    pub poly: u32,
    pub masks: [Vec<u32>; 3],
    pub y: Vec<Vec<u32>>,
    pub lifts: Vec<Lift>,
    pub separate: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Stats {
    pub d: usize,
    pub m: usize,
    pub l: usize,
    pub g: usize,
    pub gd: usize,
    pub sep: bool,
    pub groups: usize,
    pub max_group_span: usize,
}

/// Remainder of `a` divided by nonzero `b` in `F_2[t]`.
#[inline]
pub fn poly_rem(mut a: u32, b: u32) -> u32 {
    debug_assert!(b != 0);
    let db = 32 - b.leading_zeros();
    while a != 0 && 32 - a.leading_zeros() >= db {
        a ^= b << ((32 - a.leading_zeros()) - db);
    }
    a
}

/// True iff `poly` is a monic irreducible polynomial over `F_2` of exact degree
/// `deg` (`1 <= deg <= MAX_DEG`) with constant term 1.
pub fn is_irreducible_poly(deg: u8, poly: u32) -> bool {
    if !(1..=MAX_DEG).contains(&deg) {
        return false;
    }
    if (poly >> deg) != 1 || (poly & 1) != 1 {
        return false;
    }
    // Any nonconstant factor of `poly` has constant term 1, hence is odd.
    let limit = 1u32 << (deg / 2 + 1);
    let mut div = 3u32;
    while div < limit {
        if poly_rem(poly, div) == 0 {
            return false;
        }
        div += 2;
    }
    true
}

/// First monic irreducible polynomial over `F_2` of degree `deg` with constant
/// term 1, in increasing bit order.
pub fn first_irreducible_poly(deg: u8) -> Option<u32> {
    if !(1..=MAX_DEG).contains(&deg) {
        return None;
    }
    let start = (1u32 << deg) | 1;
    let end = 1u32 << (deg + 1);
    let mut poly = start;
    while poly < end {
        if is_irreducible_poly(deg, poly) {
            return Some(poly);
        }
        poly += 2;
    }
    None
}

/// Finite field `K = F_2[t] / (poly)` for `1 <= deg <= 16`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Gf2Ext {
    deg: u8,
    poly: u32,
}

impl Gf2Ext {
    pub fn new(deg: u8, poly: u32) -> Result<Self> {
        ensure!(
            is_irreducible_poly(deg, poly),
            "invalid irreducible F_2 polynomial (deg={deg}, poly={poly:#x})"
        );
        Ok(Self { deg, poly })
    }

    #[inline]
    pub const fn deg(self) -> u8 {
        self.deg
    }

    #[inline]
    pub const fn poly(self) -> u32 {
        self.poly
    }

    #[inline]
    pub const fn limit(self) -> u32 {
        1u32 << self.deg
    }

    #[inline]
    pub fn mul(self, mut a: u32, mut b: u32) -> u32 {
        debug_assert!(a < self.limit() && b < self.limit());
        let mut res = 0u32;
        while b != 0 {
            if b & 1 != 0 {
                res ^= a;
            }
            b >>= 1;
            a <<= 1;
            if (a >> self.deg) & 1 != 0 {
                a ^= self.poly;
            }
        }
        res
    }

    /// Multiplicative inverse in `K` via extended Euclidean algorithm over `F_2[t]`.
    pub fn inv(self, a: u32) -> Option<u32> {
        if a == 0 || a >= self.limit() {
            return None;
        }
        if a == 1 {
            return Some(1);
        }
        let (mut r0, mut r1) = (self.poly, a);
        let (mut t0, mut t1) = (0u32, 1u32);
        while r1 > 1 {
            let d0 = 32 - r0.leading_zeros();
            let d1 = 32 - r1.leading_zeros();
            if d0 < d1 {
                std::mem::swap(&mut r0, &mut r1);
                std::mem::swap(&mut t0, &mut t1);
            } else {
                let shift = d0 - d1;
                r0 ^= r1 << shift;
                t0 ^= t1 << shift;
            }
        }
        (r1 == 1).then(|| poly_rem(t1, self.poly))
    }

    #[inline]
    pub fn mac_in_place(self, dst: &mut [u32], coeff: u32, src: &[u32]) {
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

    /// Reduced row echelon form over the first `pivot_cols` columns.
    /// Returns `(pivot_col, row)` sorted by `pivot_col` ascending.
    pub fn rref_cols(self, rows: &[Vec<u32>], pivot_cols: usize) -> Vec<(usize, Vec<u32>)> {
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
            let inv = self.inv(v[k]).expect("nonzero field element has inverse");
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

    /// Exact `K`-rank of `rows` over `ncols` coordinates (forward elimination only).
    pub fn rank(self, rows: &[Vec<u32>], ncols: usize) -> usize {
        if rows.is_empty() || ncols == 0 {
            return 0;
        }
        let mut pivs: Vec<(usize, Vec<u32>)> = Vec::new();
        for row in rows {
            let mut v = row.clone();
            if !self.insert_pivot(&mut pivs, &mut v, ncols) {
                continue;
            }
            if pivs.len() == ncols {
                return ncols;
            }
        }
        pivs.len()
    }

    fn insert_pivot(self, pivs: &mut Vec<(usize, Vec<u32>)>, v: &mut Vec<u32>, ncols: usize) -> bool {
        for (pc, pr) in pivs.iter() {
            let coeff = v[*pc];
            if coeff != 0 {
                self.mac_in_place(v, coeff, pr);
            }
        }
        let Some(k) = v[..ncols].iter().position(|&x| x != 0) else {
            return false;
        };
        let inv = self.inv(v[k]).expect("nonzero field element has inverse");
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

    #[inline]
    pub fn reduce_mod(self, echelon: &[(usize, Vec<u32>)], v: &mut [u32]) {
        for (pc, pr) in echelon {
            let coeff = v[*pc];
            if coeff != 0 {
                self.mac_in_place(v, coeff, pr);
            }
        }
    }

    pub fn nullspace(self, rows: &[Vec<u32>], ncols: usize) -> Vec<Vec<u32>> {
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

    /// Solve `sum_j w[j] * cols[j] == rhs` over `K`.
    pub fn solve(self, cols: &[Vec<u32>], rhs: &[u32]) -> Option<Vec<u32>> {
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
        // Explicitly check the linear combination matches `rhs`.
        let mut check = vec![0u32; m];
        for (&coeff, col) in w.iter().zip(cols) {
            if coeff != 0 {
                self.mac_in_place(&mut check, coeff, col);
            }
        }
        (check == rhs).then_some(w)
    }
}

/// Binary basis of the orthogonal complement `(span_{F_2} vecs)^perp` in `F_2^a`.
fn bnull(vecs: &[u32], a: usize) -> Vec<u32> {
    let mut pivs: Vec<(usize, u32)> = Vec::new();
    for &raw in vecs {
        let mut v = raw;
        for &(pc, pr) in &pivs {
            if (v >> pc) & 1 != 0 {
                v ^= pr;
            }
        }
        if v == 0 {
            continue;
        }
        let p = v.trailing_zeros() as usize;
        for &mut (_, ref mut pr) in &mut pivs {
            if (*pr >> p) & 1 != 0 {
                *pr ^= v;
            }
        }
        let pos = pivs.partition_point(|&(pc, _)| pc < p);
        pivs.insert(pos, (p, v));
    }
    let mut is_piv = 0u32;
    for &(pc, _) in &pivs {
        is_piv |= 1u32 << pc;
    }
    let mut out = Vec::with_capacity(a.saturating_sub(pivs.len()));
    for free in 0..a {
        if (is_piv >> free) & 1 != 0 {
            continue;
        }
        let mut h = 1u32 << free;
        for &(pc, pr) in &pivs {
            if (pr >> free) & 1 != 0 {
                h |= 1u32 << pc;
            }
        }
        out.push(h);
    }
    out
}

/// Build the `b x c` matrix `T_mask` over `K` (row `j` indexed by mode `B`, col `o` by mode `C`).
pub fn slice_k(t: &TensorF2, mask: &[u32]) -> Vec<Vec<u32>> {
    let [a, b, c] = t.dims;
    let mut mat = vec![vec![0u32; c]; b];
    for i in 0..a {
        let mi = mask[i];
        if mi == 0 {
            continue;
        }
        let row = &t.bits[i * b..(i + 1) * b];
        for (j, &word) in row.iter().enumerate() {
            for o in ones(word) {
                mat[j][o] ^= mi;
            }
        }
    }
    mat
}

/// Evaluate `T_mask(y) in K^c` for `y in K^b`.
pub fn apply_slice(k: Gf2Ext, mat: &[Vec<u32>], y: &[u32]) -> Vec<u32> {
    let c = mat.first().map_or(0, Vec::len);
    let mut out = vec![0u32; c];
    for (&yj, row) in y.iter().zip(mat) {
        if yj != 0 {
            k.mac_in_place(&mut out, yj, row);
        }
    }
    out
}

/// Evaluate `<mask, u>` in `K` for a binary label `u in F_2^a`.
#[inline]
fn kval(mask: &[u32], u: u32) -> u32 {
    let mut acc = 0u32;
    for i in ones(u) {
        acc ^= mask[i];
    }
    acc
}

/// Check the ratio-class separation condition on `Y` using precomputed columns
/// `vis_cols[i * c + o][t] = (T_{e_i} Y[t])[o]`.
fn check_separated(
    k: Gf2Ext,
    a: usize,
    c: usize,
    masks: &[Vec<u32>; 3],
    vis_cols: &[Vec<u32>],
    m: usize,
) -> Result<(bool, usize, usize)> {
    if m == 0 {
        return Ok((true, 0, 0));
    }
    let mut groups: BTreeMap<(u32, u32), Vec<u32>> = BTreeMap::new();
    let total = 1u32 << a;
    for u in 1..total {
        let lv = kval(&masks[0], u);
        let il = k.inv(lv).context("zero L evaluation on binary label")?;
        let key = (k.mul(il, kval(&masks[1], u)), k.mul(il, kval(&masks[2], u)));
        groups.entry(key).or_default().push(u);
    }
    let n_groups = groups.len();
    let mut max_span = 0usize;
    let mut pivs: Vec<(usize, Vec<u32>)> = Vec::with_capacity(m);
    let mut col = vec![0u32; m];
    for gg in groups.values() {
        let h_basis = bnull(gg, a);
        let span = a - h_basis.len();
        if span > max_span {
            max_span = span;
        }
        if h_basis.len() * c < m {
            return Ok((false, n_groups, max_span));
        }
        pivs.clear();
        let mut full = false;
        'outer: for &h in &h_basis {
            for o in 0..c {
                col.fill(0);
                for i in ones(h) {
                    let src = &vis_cols[i * c + o];
                    for (dst, &s) in col.iter_mut().zip(src) {
                        *dst ^= s;
                    }
                }
                let mut v = col.clone();
                if k.insert_pivot(&mut pivs, &mut v, m) && pivs.len() == m {
                    full = true;
                    break 'outer;
                }
            }
        }
        if !full {
            return Ok((false, n_groups, max_span));
        }
    }
    Ok((true, n_groups, max_span))
}

/// Minimum `h` lower bound from exact Rule A invariants `(d, m, l, g, gd, sep)`.
/// Guaranteed to return a value in `d + m ..= d + 3 * m`.
pub fn lower_bound_from_stats(d: usize, m: usize, l: usize, g: usize, gd: usize, sep: bool) -> usize {
    for h in 0..=2 * m {
        let p_hi = m.min(2 * h);
        for p in 0..=p_hi {
            let q_hi = h.min(2 * p);
            let q_lo = p.div_ceil(2);
            if q_lo > q_hi {
                continue;
            }
            for q in q_lo..=q_hi {
                if sep && p < m && q == 2 * p {
                    continue;
                }
                if g > q + l * (2 * h - p) {
                    continue;
                }
                if gd > h + l * p {
                    continue;
                }
                return d + m + h;
            }
        }
    }
    unreachable!("(h=2m, p=m, q=2m) always satisfies the Rule A constraints")
}

/// Verify that no nonnegative integers `(h, p, q)` with `d + m + h <= cap`
/// satisfy the Rule A constraints.
fn check_contradiction(
    d: usize,
    m: usize,
    l: usize,
    g: usize,
    gd: usize,
    sep: bool,
    cap: usize,
) -> Result<()> {
    let base = d.checked_add(m).context("rank overflow")?;
    if base > cap {
        return Ok(());
    }
    let max_h = cap - base;
    ensure!(max_h < 2 * m, "simultaneous lifts bound does not exceed cap");
    for h in 0..=max_h {
        let p_hi = m.min(2 * h);
        for p in 0..=p_hi {
            let q_hi = h.min(2 * p);
            let q_lo = p.div_ceil(2);
            if q_lo > q_hi {
                continue;
            }
            for q in q_lo..=q_hi {
                if sep && p < m && q == 2 * p {
                    continue;
                }
                let g_lim = (2 * h - p)
                    .checked_mul(l)
                    .and_then(|v| v.checked_add(q))
                    .context("g bound overflow")?;
                let gd_lim = p
                    .checked_mul(l)
                    .and_then(|v| v.checked_add(h))
                    .context("g' bound overflow")?;
                if g <= g_lim && gd <= gd_lim {
                    bail!("simultaneous lifts feasible triple (h={h}, p={p}, q={q}) <= cap {cap}");
                }
            }
        }
    }
    Ok(())
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    ensure!(
        perm.iter().all(|&x| x < 3)
            && perm[0] != perm[1]
            && perm[0] != perm[2]
            && perm[1] != perm[2],
        "simultaneous lifts invalid axis permutation"
    );
    Ok(perm.map(usize::from))
}

fn check_elem_vec(v: &[u32], len: usize, limit: u32, label: &str) -> Result<()> {
    ensure!(v.len() == len, "simultaneous lifts {label} length");
    ensure!(
        v.iter().all(|&x| x < limit),
        "simultaneous lifts {label} element out of field"
    );
    Ok(())
}

/// Compute exact Rule A invariants for witness `w` on tensor `t` without enforcing `cap`.
/// Fails if any algebraic premise (field, perm, `L` independence, `Y` independence/visibility,
/// vanishing of `T_L, T_P, T_Q` on `Y`, lift identity `T_L X_j = T_{Z_j}|_Y`) fails.
/// When `require_sep` is true and `w.separate` is true, fails if separation fails.
pub fn compute_stats(t: &TensorF2, w: &Witness, require_sep: bool) -> Result<Stats> {
    let order = check_perm(w.perm)?;
    let r = t.permute(order);
    let [a, b, c] = r.dims;
    ensure!(
        (1..=MAX_A).contains(&a) && (1..=MAX_B).contains(&b) && (1..=32).contains(&c),
        "simultaneous lifts tensor shape"
    );
    let k = Gf2Ext::new(w.degree, w.poly)?;
    let limit = k.limit();
    for mask in &w.masks {
        check_elem_vec(mask, a, limit, "mask")?;
    }
    let m = w.y.len();
    ensure!(m <= MAX_M && m <= b, "simultaneous lifts Y dimension");
    for y in &w.y {
        check_elem_vec(y, b, limit, "Y column")?;
    }
    let l = w.lifts.len();
    ensure!(l <= MAX_LIFTS, "simultaneous lifts lift count");
    for lift in &w.lifts {
        check_elem_vec(&lift.z, a, limit, "Z mask")?;
        ensure!(lift.x.len() == m, "simultaneous lifts X column count");
        for x in &lift.x {
            check_elem_vec(x, b, limit, "X column")?;
        }
    }

    // L must have F_2-linearly independent coordinates so a_i(L) != 0 for all nonzero binary a_i.
    ensure!(
        rank(w.masks[0].iter().copied()) == a,
        "simultaneous lifts L coordinates not F2-independent"
    );
    // Y must be linearly independent over K.
    ensure!(
        k.rank(&w.y, b) == m,
        "simultaneous lifts Y columns not K-independent"
    );

    // Precompute vis_cols[i * c + o][t] = (T_{e_i} Y[t])[o].
    let mut vis_cols = vec![vec![0u32; m]; a * c];
    for (ti, y) in w.y.iter().enumerate() {
        for i in 0..a {
            let row = &r.bits[i * b..(i + 1) * b];
            for (j, &yj) in y.iter().enumerate() {
                if yj == 0 {
                    continue;
                }
                for o in ones(row[j]) {
                    vis_cols[i * c + o][ti] ^= yj;
                }
            }
        }
    }
    ensure!(
        k.rank(&vis_cols, m) == m,
        "simultaneous lifts Y not visible across slices"
    );

    let m_l = slice_k(&r, &w.masks[0]);
    let m_p = slice_k(&r, &w.masks[1]);
    let m_q = slice_k(&r, &w.masks[2]);
    for y in &w.y {
        ensure!(
            apply_slice(k, &m_l, y).iter().all(|&v| v == 0),
            "simultaneous lifts T_L does not vanish on Y"
        );
        ensure!(
            apply_slice(k, &m_p, y).iter().all(|&v| v == 0),
            "simultaneous lifts T_P does not vanish on Y"
        );
        ensure!(
            apply_slice(k, &m_q, y).iter().all(|&v| v == 0),
            "simultaneous lifts T_Q does not vanish on Y"
        );
    }

    let mut per_lift = Vec::with_capacity(l);
    let mut all_j = Vec::with_capacity(l * m);
    for lift in &w.lifts {
        let m_z = slice_k(&r, &lift.z);
        let mut j_vecs = Vec::with_capacity(m);
        let mut p_outs = Vec::with_capacity(m);
        let mut q_outs = Vec::with_capacity(m);
        for (ti, y) in w.y.iter().enumerate() {
            let jy = apply_slice(k, &m_z, y);
            let lx = apply_slice(k, &m_l, &lift.x[ti]);
            ensure!(lx == jy, "simultaneous lifts T_L X_j != T_{{Z_j}} on Y");
            p_outs.push(apply_slice(k, &m_p, &lift.x[ti]));
            q_outs.push(apply_slice(k, &m_q, &lift.x[ti]));
            all_j.push(jy.clone());
            j_vecs.push(jy);
        }
        let e_j = k.rref_cols(&j_vecs, c);
        per_lift.push((e_j, p_outs, q_outs));
    }

    let (g, gd) = if l == 0 || m == 0 {
        (0, 0)
    } else {
        // g = rank [(u, v) -> (T_P X_j u + T_Q X_j v mod V_j)_j].
        let mut g_rows = vec![vec![0u32; l * c]; 2 * m];
        for (ji, (e_j, p_outs, q_outs)) in per_lift.iter().enumerate() {
            let off = ji * c;
            for ti in 0..m {
                let mut pv = p_outs[ti].clone();
                k.reduce_mod(e_j, &mut pv);
                g_rows[ti][off..off + c].copy_from_slice(&pv);
                let mut qv = q_outs[ti].clone();
                k.reduce_mod(e_j, &mut qv);
                g_rows[m + ti][off..off + c].copy_from_slice(&qv);
            }
        }
        let g = k.rank(&g_rows, l * c);

        // g' = rank [(y_j)_j -> (sum_j T_P X_j y_j, sum_j T_Q X_j y_j) mod (V + V)].
        let e_sum = k.rref_cols(&all_j, c);
        let mut gd_rows = Vec::with_capacity(l * m);
        for (_, p_outs, q_outs) in &per_lift {
            for ti in 0..m {
                let mut row = vec![0u32; 2 * c];
                let mut pv = p_outs[ti].clone();
                k.reduce_mod(&e_sum, &mut pv);
                row[..c].copy_from_slice(&pv);
                let mut qv = q_outs[ti].clone();
                k.reduce_mod(&e_sum, &mut qv);
                row[c..].copy_from_slice(&qv);
                gd_rows.push(row);
            }
        }
        let gd = k.rank(&gd_rows, 2 * c);
        (g, gd)
    };

    let (sep, groups, max_group_span) = if w.separate {
        let res = check_separated(k, a, c, &w.masks, &vis_cols, m)?;
        if require_sep {
            ensure!(res.0, "simultaneous lifts separation check failed");
        }
        res
    } else {
        (false, 0, 0)
    };

    let d = r.support(2).len();
    Ok(Stats {
        d,
        m,
        l,
        g,
        gd,
        sep,
        groups,
        max_group_span,
    })
}

pub fn verify(t: &TensorF2, r: usize, w: &Witness) -> Result<()> {
    let stats = compute_stats(t, w, true)?;
    check_contradiction(
        stats.d,
        stats.m,
        stats.l,
        stats.g,
        stats.gd,
        stats.sep,
        r,
    )
}

impl Witness {
    pub fn pack(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        ensure!(
            is_irreducible_poly(self.degree, self.poly),
            "simultaneous lifts invalid polynomial"
        );
        let a = self.masks[0].len();
        ensure!((1..=MAX_A).contains(&a), "simultaneous lifts a bound");
        let limit = 1u32 << self.degree;
        for mask in &self.masks {
            check_elem_vec(mask, a, limit, "mask")?;
        }
        let m = self.y.len();
        let b = self.y.first().map_or_else(
            || self.lifts.iter().find_map(|lf| lf.x.first().map(Vec::len)).unwrap_or(0),
            Vec::len,
        );
        ensure!(
            m <= MAX_M && b <= MAX_B && (m == 0 || b >= 1),
            "simultaneous lifts Y shape"
        );
        for y in &self.y {
            check_elem_vec(y, b, limit, "Y column")?;
        }
        let l = self.lifts.len();
        ensure!(l <= MAX_LIFTS, "simultaneous lifts lift count");
        for lift in &self.lifts {
            check_elem_vec(&lift.z, a, limit, "Z mask")?;
            ensure!(lift.x.len() == m, "simultaneous lifts X column count");
            for x in &lift.x {
                check_elem_vec(x, b, limit, "X column")?;
            }
        }

        let width = if self.degree <= 8 { 1usize } else { 2usize };
        let n_elems = 3usize
            .checked_mul(a)
            .and_then(|v| v.checked_add(m * b))
            .and_then(|v| v.checked_add(l * (a + m * b)))
            .context("simultaneous lifts element count overflow")?;
        let total = 12usize
            .checked_add(n_elems * width)
            .context("simultaneous lifts wire size overflow")?;
        ensure!(total <= MAX_BYTES, "simultaneous lifts payload exceeds limit");

        let mut out = Vec::with_capacity(total);
        out.push(WIRE_VERSION);
        out.extend_from_slice(&self.perm);
        out.push(self.degree);
        out.extend_from_slice(&self.poly.to_le_bytes());
        out.push(a as u8);
        out.push(b as u8);
        out.push(m as u8);
        out.push(l as u8);
        out.push(u8::from(self.separate));
        let push_elem = |buf: &mut Vec<u8>, v: u32| {
            if width == 1 {
                buf.push(v as u8);
            } else {
                buf.extend_from_slice(&(v as u16).to_le_bytes());
            }
        };
        for mask in &self.masks {
            for &v in mask {
                push_elem(&mut out, v);
            }
        }
        for y in &self.y {
            for &v in y {
                push_elem(&mut out, v);
            }
        }
        for lift in &self.lifts {
            for &v in &lift.z {
                push_elem(&mut out, v);
            }
            for x in &lift.x {
                for &v in x {
                    push_elem(&mut out, v);
                }
            }
        }
        Ok(out)
    }

    pub fn unpack(mut buf: &[u8]) -> Result<Box<Self>> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
            let (head, tail) = b
                .split_at_checked(n)
                .context("truncated simultaneous lifts payload")?;
            *b = tail;
            Ok(head)
        }
        ensure!(buf.len() <= MAX_BYTES, "oversized simultaneous lifts payload");
        let version = take(&mut buf, 1)?[0];
        ensure!(version == WIRE_VERSION, "simultaneous lifts wire version");
        let p = take(&mut buf, 3)?;
        let perm = [p[0], p[1], p[2]];
        let _ = check_perm(perm)?;
        let degree = take(&mut buf, 1)?[0];
        let poly = u32::from_le_bytes(take(&mut buf, 4)?.try_into().unwrap());
        ensure!(
            is_irreducible_poly(degree, poly),
            "simultaneous lifts invalid polynomial"
        );
        let hdr = take(&mut buf, 5)?;
        let a = hdr[0] as usize;
        let b = hdr[1] as usize;
        let m = hdr[2] as usize;
        let l = hdr[3] as usize;
        let sep_byte = hdr[4];
        ensure!(sep_byte <= 1, "simultaneous lifts invalid separate flag");
        let separate = sep_byte == 1;
        ensure!(
            (1..=MAX_A).contains(&a)
                && b <= MAX_B
                && (m == 0 || b >= 1)
                && m <= MAX_M
                && m <= b
                && l <= MAX_LIFTS,
            "simultaneous lifts header bounds"
        );
        let width = if degree <= 8 { 1usize } else { 2usize };
        let limit = 1u32 << degree;
        let n_elems = 3usize
            .checked_mul(a)
            .and_then(|v| v.checked_add(m * b))
            .and_then(|v| v.checked_add(l * (a + m * b)))
            .context("simultaneous lifts element count overflow")?;
        ensure!(
            buf.len() == n_elems * width,
            "simultaneous lifts payload length mismatch"
        );
        let take_vec = |src: &mut &[u8], len: usize| -> Result<Vec<u32>> {
            let mut v = Vec::with_capacity(len);
            for _ in 0..len {
                let x = if width == 1 {
                    u32::from(take(src, 1)?[0])
                } else {
                    u32::from(u16::from_le_bytes(take(src, 2)?.try_into().unwrap()))
                };
                ensure!(x < limit, "simultaneous lifts element out of field");
                v.push(x);
            }
            Ok(v)
        };
        let masks = [
            take_vec(&mut buf, a)?,
            take_vec(&mut buf, a)?,
            take_vec(&mut buf, a)?,
        ];
        let mut y = Vec::with_capacity(m);
        for _ in 0..m {
            y.push(take_vec(&mut buf, b)?);
        }
        let mut lifts = Vec::with_capacity(l);
        for _ in 0..l {
            let z = take_vec(&mut buf, a)?;
            let mut x = Vec::with_capacity(m);
            for _ in 0..m {
                x.push(take_vec(&mut buf, b)?);
            }
            lifts.push(Lift { z, x });
        }
        ensure!(buf.is_empty(), "trailing simultaneous lifts payload");
        Ok(Box::new(Self {
            perm,
            degree,
            poly,
            masks,
            y,
            lifts,
            separate,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Step, encode, verify_bytes};

    fn mm_tensor(m: usize, n: usize, p: usize) -> TensorF2 {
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

    fn mm234_witness() -> Witness {
        // Exact witness from ASTRA1_REPORT.md Section A:
        // perm=(0,2,1), deg=6, first irreducible t^6+t+1=67,
        // L=(1,4,16,2,8,32), P=(0,1,0,0,2,0), Q=(0,0,1,0,0,2), Z_1=(1,4,16,0,0,0),
        // Y columns (t e_i, e_i), lifts (t e_i, 0) for i=0..4.
        let mut y = Vec::new();
        let mut x = Vec::new();
        for i in 0..4 {
            let mut ycol = vec![0u32; 8];
            ycol[i] = 2; // t
            ycol[4 + i] = 1;
            y.push(ycol);
            let mut xcol = vec![0u32; 8];
            xcol[i] = 2; // t
            x.push(xcol);
        }
        Witness {
            perm: [0, 2, 1],
            degree: 6,
            poly: first_irreducible_poly(6).unwrap(),
            masks: [
                vec![1, 4, 16, 2, 8, 32],
                vec![0, 1, 0, 0, 2, 0],
                vec![0, 0, 1, 0, 0, 2],
            ],
            y,
            lifts: vec![Lift {
                z: vec![1, 4, 16, 0, 0, 0],
                x,
            }],
            separate: true,
        }
    }

    #[test]
    fn field_arithmetic_and_irreducibility_are_exact() {
        assert_eq!(first_irreducible_poly(1), Some(3));
        assert_eq!(first_irreducible_poly(2), Some(7));
        assert_eq!(first_irreducible_poly(3), Some(11));
        assert_eq!(first_irreducible_poly(4), Some(19));
        assert_eq!(first_irreducible_poly(6), Some(67));
        assert_eq!(first_irreducible_poly(9), Some(515));
        assert!(!is_irreducible_poly(0, 1));
        assert!(!is_irreducible_poly(17, (1 << 17) | 1));
        assert!(!is_irreducible_poly(2, 5)); // (t+1)^2
        assert!(!is_irreducible_poly(4, 21)); // (t^2+t+1)^2
        assert!(!is_irreducible_poly(6, 66)); // even (divisible by t)
        assert!(!is_irreducible_poly(6, 3)); // wrong degree

        for deg in 1..=8u8 {
            let poly = first_irreducible_poly(deg).unwrap();
            let k = Gf2Ext::new(deg, poly).unwrap();
            for a in 1..k.limit() {
                let inv = k.inv(a).unwrap();
                assert!(inv < k.limit());
                assert_eq!(k.mul(a, inv), 1, "deg={deg} poly={poly} a={a}");
                assert_eq!(k.mul(inv, a), 1);
            }
            assert_eq!(k.inv(0), None);
        }
        // Check a larger degree (deg=16) inverse round-trip on samples.
        let p16 = first_irreducible_poly(16).unwrap();
        let k16 = Gf2Ext::new(16, p16).unwrap();
        for a in [1u32, 2, 3, 7, 255, 0x1234, 0xBEEF, 0xFFFF] {
            let inv = k16.inv(a).unwrap();
            assert_eq!(k16.mul(a, inv), 1);
        }
    }

    #[test]
    fn mm234_round_trip_and_adversarial_tampering() -> Result<()> {
        let t = mm_tensor(2, 3, 4);
        let w = mm234_witness();
        let st = compute_stats(&t, &w, true)?;
        assert_eq!((st.d, st.m, st.l, st.g, st.gd, st.sep), (12, 4, 1, 8, 4, true));
        assert_eq!(st.groups, 49);
        assert_eq!(st.max_group_span, 2);
        assert_eq!(lower_bound_from_stats(st.d, st.m, st.l, st.g, st.gd, st.sep), 20);

        let step = Step::SimultaneousLifts(Box::new(w.clone()));
        let (bytes, raw_len) = encode(&t, 19, &step)?;
        let (decoded, decoded_len) = verify_bytes(&t, 19, &bytes)?;
        assert_eq!(decoded, step);
        assert_eq!(decoded_len, raw_len);
        assert_eq!(decoded.name(), "SimultaneousLifts");

        // Wrong cap (cap=20 is feasible).
        assert!(verify_bytes(&t, 20, &bytes).is_err());
        let (rebound_20, _) = encode(&t, 20, &step)?;
        assert!(verify_bytes(&t, 20, &rebound_20).is_err());
        assert!(verify_bytes(&t, 19, &rebound_20).is_err());

        // Truncated & trailing bytes.
        assert!(verify_bytes(&t, 19, &bytes[..bytes.len() - 1]).is_err());
        let mut trailing = bytes.clone();
        trailing.push(b'!');
        assert!(verify_bytes(&t, 19, &trailing).is_err());

        // Repeated axis in perm.
        let mut bad_perm = w.clone();
        bad_perm.perm = [0, 0, 1];
        assert!(bad_perm.pack().is_err());
        assert!(crate::verify(&t, 19, &Step::SimultaneousLifts(Box::new(bad_perm))).is_err());

        // Zeroed L coordinate (breaks F_2 independence).
        let mut bad_l = w.clone();
        bad_l.masks[0][0] = 0;
        let (z, _) = encode(&t, 19, &Step::SimultaneousLifts(Box::new(bad_l)))?;
        assert!(verify_bytes(&t, 19, &z).is_err());

        // Zeroed Y column (breaks K-independence).
        let mut bad_y = w.clone();
        bad_y.y[0].fill(0);
        let (z, _) = encode(&t, 19, &Step::SimultaneousLifts(Box::new(bad_y)))?;
        assert!(verify_bytes(&t, 19, &z).is_err());

        // Broken lift identity T_L X_j = T_{Z_j}|_Y.
        let mut bad_lift = w.clone();
        bad_lift.lifts[0].x[0][0] ^= 1;
        let (z, _) = encode(&t, 19, &Step::SimultaneousLifts(Box::new(bad_lift)))?;
        assert!(verify_bytes(&t, 19, &z).is_err());

        // Reducible polynomial rejected in unpack and verify: (t^3 + t + 1)^2 = t^6 + t^2 + 1.
        let mut bad_poly = w.clone();
        bad_poly.poly = (1 << 6) | (1 << 2) | 1;
        assert!(!is_irreducible_poly(6, bad_poly.poly));
        assert!(bad_poly.pack().is_err());
        assert!(crate::verify(&t, 19, &Step::SimultaneousLifts(Box::new(bad_poly))).is_err());

        // Out-of-field element rejected on unpack.
        let mut packed = w.pack()?;
        packed[14] = 0x40; // >= 2^6 in masks[0][0]
        assert!(Witness::unpack(&packed).is_err());

        // Trailing payload byte rejected on unpack.
        let mut packed_extra = w.pack()?;
        packed_extra.push(0);
        assert!(Witness::unpack(&packed_extra).is_err());

        // Non-vanishing T_P on Y rejected.
        let mut bad_p = w;
        bad_p.masks[1][0] = 1;
        let (z, _) = encode(&t, 19, &Step::SimultaneousLifts(Box::new(bad_p)))?;
        assert!(verify_bytes(&t, 19, &z).is_err());
        Ok(())
    }
}
