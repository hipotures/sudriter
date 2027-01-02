//! Zero-trust verifier and wire codec for `CoupledConductors` (SDT v2 opcode 44).
//!
//! Universal two-sided coupled-conductor lower-bound rule over `K = F_2(T_1, ..., T_v)`
//! for arbitrary binary 3-tensors (`a, b, c in 1..=32`) across all 6 `S_3` axis
//! permutations, invariant under `GL(a) x GL(b) x GL(c)`.
//!
//! Implements:
//! - Exact rectangle restriction + quotient by defect space `X` + `bonus` output
//!   slice reduction (`r = cap - bonus`, handling `cap < bonus` as immediate UNSAT).
//! - Exact canonical subspace restriction verification over ALL binary `j`-dim
//!   subspaces (`subspace_count <= 256`), sharing a proof only after literal
//!   canonical equality (or explicit per-subspace mapping with every proof verified
//!   and referenced) via standard recursive SDT v2 `Step` child verification.
//! - Complete signed-arithmetic (`i64`) enumeration of `(q, rho, p, z, f, e)` tuples:
//!   inherited `MovingProducts` skew/gluing/quadric/second-conductor/three-map filters,
//!   §2.2 subspace growth `G(a, z)`, §3 transfer/symmetry, §3.1 support price `J_*`
//!   and point-flip, §3.2 growth-one plane-width `e <= 2*(t - ceil(G(n-2,z)/v))`,
//!   §4 split flattening & defect space (`saturation`, `one-direction`,
//!   `one-defect-left`, `one-defect-right`), §4.1 square `rank_cone` (sharpened to
//!   `J_* >= 1`), and §6 `binary_shadow`/`point_code`/`binary-triangle` (without
//!   `line_bound`).
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[44, perm: u8 (0..=5), meta_len: varint, meta_bytes..., child_0, ..., child_{k-1}]`
//! where `meta_bytes` encodes:
//!   `[schema=1, P, n, t, a_masks[P*n], b_masks[P*t], num_groups, group_0..group_{g-1}]`.
use crate::{
    Step, TensorF2,
    moving_products::{rref_subspaces, subspace_count},
    ones,
    output_transfer::{perm_from_index, perm_index},
    rank,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_BYTES: usize = 131_072;
pub const MAX_DIM: usize = 32;
pub const MIN_P: usize = 2;
pub const MAX_P: usize = 7;
pub const MIN_N: usize = 3;
pub const MAX_N: usize = 6;
pub const MIN_T: usize = 2;
pub const MAX_T: usize = 10;
pub const MAX_M: usize = 28;
pub const MAX_GROUPS: usize = 6;
pub const MAX_SUBSPACES: usize = 256;
pub const MAX_TOTAL_PROOFS: usize = 64;
pub const MAX_CHILD_CAP: usize = 65_535;
const WIRE_SCHEMA: u8 = 1;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ChildProofSpec {
    /// Single child `Step` shared across every binary `j`-subspace after checking
    /// literal canonical equality of all restricted tensors.
    Shared,
    /// Explicit per-subspace proof indices in canonical RREF order. Subspaces
    /// sharing a proof index must yield literally equal canonical tensors, and
    /// every proof in this group must be referenced.
    Explicit {
        num_proofs: u16,
        plane_to_proof: Vec<u16>,
    },
}

impl ChildProofSpec {
    pub fn proof_count(&self) -> usize {
        match self {
            Self::Shared => 1,
            Self::Explicit { num_proofs, .. } => usize::from(*num_proofs),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChildGroup {
    pub side: u8,
    pub j: u8,
    pub lower: u16,
    pub spec: ChildProofSpec,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub p_blocks: u8,
    pub n: u8,
    pub t: u8,
    pub a_masks: Vec<u32>,
    pub b_masks: Vec<u32>,
    pub groups: Vec<ChildGroup>,
    pub children: Vec<Step>,
}

/// Decoded metadata header prior to reading `num_children` child `Step`s.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessMeta {
    pub perm: [u8; 3],
    pub p_blocks: u8,
    pub n: u8,
    pub t: u8,
    pub a_masks: Vec<u32>,
    pub b_masks: Vec<u32>,
    pub groups: Vec<ChildGroup>,
}

/// Verified quotiented rectangle data extracted by [`inspect`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Inspected {
    pub n: usize,
    pub t: usize,
    pub v: usize,
    pub p_blocks: usize,
    pub defect: usize,
    pub d0: usize,
    pub bonus: i64,
    pub cut: Vec<Vec<u32>>,
}

/// Diagnostic result of [`decide_detailed`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Decision {
    pub unsat: bool,
    pub rows: usize,
    pub loss: i64,
    pub reasons: BTreeMap<&'static str, usize>,
    pub first_open: Option<[i64; 6]>,
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    let idx = perm_index(perm)?;
    let _ = perm_from_index(idx)?;
    Ok(perm.map(usize::from))
}

#[inline]
fn within_bits(val: u32, dim: usize) -> bool {
    dim <= MAX_DIM && u64::from(val) < (1u64 << dim)
}

#[inline]
fn contract_left_row(bits: &[u32], b: usize, u: u32, out: &mut [u32]) {
    out.fill(0);
    for i in ones(u) {
        let src = &bits[i * b..(i + 1) * b];
        for (dst, &s) in out.iter_mut().zip(src) {
            *dst ^= s;
        }
    }
}

#[inline]
fn apply_row(row: &[u32], v: u32) -> u32 {
    let mut acc = 0u32;
    for j in ones(v) {
        acc ^= row[j];
    }
    acc
}

/// Exact quotient/basis projection into the first independent subsequence
/// (highest set bit pivot, matching `linear.py:compact`).
fn compact_outputs(vecs: impl Iterator<Item = u32>) -> (Vec<u32>, usize) {
    let mut piv: [(u32, u32); 32] = [(0, 0); 32];
    let mut dim = 0usize;
    let mut out = Vec::new();
    for mut x in vecs {
        let mut tag = 0u32;
        while x != 0 {
            let bit = (31 - x.leading_zeros()) as usize;
            let (pv, pc) = piv[bit];
            if pv == 0 {
                debug_assert!(dim < 32);
                let u = 1u32 << dim;
                dim += 1;
                piv[bit] = (x, u ^ tag);
                tag = u;
                break;
            }
            x ^= pv;
            tag ^= pc;
        }
        out.push(tag);
    }
    (out, dim)
}

/// First independent column indices of an `m_rows x b` matrix of `u32` entries.
fn basis_col_ids(rows: &[Vec<u32>], b: usize) -> Vec<usize> {
    let m_rows = rows.len();
    let mut piv: BTreeMap<(usize, u32), Vec<u32>> = BTreeMap::new();
    let mut keep = Vec::new();
    for j in 0..b {
        let mut col: Vec<u32> = (0..m_rows).map(|i| rows[i][j]).collect();
        let mut lead = 0usize;
        let mut indep = false;
        while lead < m_rows {
            if col[lead] == 0 {
                lead += 1;
                continue;
            }
            let bit = 31 - col[lead].leading_zeros();
            let key = (lead, bit);
            if let Some(p) = piv.get(&key) {
                for r in lead..m_rows {
                    col[r] ^= p[r];
                }
            } else {
                piv.insert(key, col);
                indep = true;
                break;
            }
        }
        if indep {
            keep.push(j);
        }
    }
    keep
}

/// Canonicalize a matrix of `u32` output masks (matching `linear.py:canon`).
fn canonicalize_matrix(mat: &[Vec<u32>]) -> Result<TensorF2> {
    ensure!(!mat.is_empty() && !mat[0].is_empty(), "empty restriction matrix");
    let rows = mat.len();
    let b = mat[0].len();
    ensure!(rows <= MAX_DIM, "restriction row count {rows} exceeds {MAX_DIM}");
    let keep = basis_col_ids(mat, b);
    ensure!(
        !keep.is_empty() && keep.len() <= MAX_DIM,
        "restriction column count {} out of bounds",
        keep.len()
    );
    let (bits, c_out) = compact_outputs(
        mat.iter()
            .flat_map(|row| keep.iter().map(move |&j| row[j])),
    );
    ensure!(
        (1..=MAX_DIM).contains(&c_out),
        "restriction output dimension {c_out} out of bounds"
    );
    let tensor = TensorF2 {
        dims: [rows, keep.len(), c_out],
        bits,
    };
    tensor.validate()?;
    Ok(tensor)
}

/// Validate the rectangle parameters, independent masks, quotient space `X`,
/// and output `bonus = d0 - n*t - defect` directly from `t` and `(perm, P, n, t, a_masks, b_masks)`.
pub fn inspect(
    t_tensor: &TensorF2,
    perm: [u8; 3],
    p_blocks: usize,
    n: usize,
    t: usize,
    a_masks: &[u32],
    b_masks: &[u32],
) -> Result<Inspected> {
    t_tensor.validate()?;
    let perm_u = check_perm(perm)?;
    let r = t_tensor.permute(perm_u);
    let [a, b, c] = r.dims;
    ensure!(
        (1..=MAX_DIM).contains(&a) && (1..=MAX_DIM).contains(&b) && (1..=MAX_DIM).contains(&c),
        "coupled conductors oriented shape {a}x{b}x{c} out of bounds"
    );
    ensure!(
        (MIN_P..=MAX_P).contains(&p_blocks),
        "coupled conductors P={p_blocks} out of range {MIN_P}..={MAX_P}"
    );
    let v = p_blocks - 1;
    let m = v.checked_mul(t).context("coupled conductors v*t overflow")?;
    ensure!(
        (MIN_N..=MAX_N).contains(&n)
            && (MIN_T..=MAX_T).contains(&t)
            && m <= MAX_M
            && m >= n,
        "coupled conductors (P={p_blocks}, n={n}, t={t}) out of bounds"
    );
    let pn = p_blocks
        .checked_mul(n)
        .context("coupled conductors P*n overflow")?;
    let pt = p_blocks
        .checked_mul(t)
        .context("coupled conductors P*t overflow")?;
    ensure!(pn <= a && pt <= b, "coupled conductors masks exceed axis dims");
    ensure!(
        a_masks.len() == pn && b_masks.len() == pt,
        "coupled conductors mask count mismatch"
    );
    ensure!(
        a_masks.iter().all(|&x| x != 0 && within_bits(x, a)),
        "coupled conductors invalid left mask"
    );
    ensure!(
        b_masks.iter().all(|&y| y != 0 && within_bits(y, b)),
        "coupled conductors invalid right mask"
    );
    ensure!(
        rank(a_masks.iter().copied()) == pn,
        "coupled conductors left masks not independent"
    );
    ensure!(
        rank(b_masks.iter().copied()) == pt,
        "coupled conductors right masks not independent"
    );

    let nt = n.checked_mul(t).context("coupled conductors n*t overflow")?;
    ensure!(nt <= c, "coupled conductors n*t={nt} exceeds output dim {c}");

    // cut[row][col] = T_r(a_masks[row], b_masks[col]).
    let mut row_buf = vec![0u32; b];
    let mut cut = Vec::with_capacity(pn);
    for &am in a_masks {
        contract_left_row(&r.bits, b, am, &mut row_buf);
        let mut crow = Vec::with_capacity(pt);
        for &bm in b_masks {
            crow.push(apply_row(&row_buf, bm));
        }
        cut.push(crow);
    }

    // Check base block C = cut[0..n][0..t] has full rank n*t.
    let c_rk = rank((0..n).flat_map(|i| cut[i][..t].iter().copied()));
    ensure!(
        c_rk == nt,
        "coupled conductors base block rank {c_rk} != {nt}"
    );

    // Build defect/error space X = <cut[i][j] ^ ([i/n == j/t] * C[i%n][j%t])>.
    let mut errors = Vec::with_capacity(pn * pt);
    for i in 0..pn {
        let ai = i / n;
        let ri = i % n;
        for j in 0..pt {
            let bj = j / t;
            let cj = j % t;
            let expected = if ai == bj { cut[ri][cj] } else { 0 };
            errors.push(cut[i][j] ^ expected);
        }
    }
    let defect = rank(errors.iter().copied());
    if defect > 0 {
        let err_len = errors.len();
        let (packed, cut_dim) = compact_outputs(
            errors
                .into_iter()
                .chain(cut.iter().flat_map(|row| row.iter().copied())),
        );
        ensure!(
            cut_dim == defect + nt,
            "coupled conductors base block not independent mod X (cut_dim={cut_dim}, defect={defect}, nt={nt})"
        );
        debug_assert!(defect < 32);
        let tail = &packed[err_len..];
        for i in 0..pn {
            for j in 0..pt {
                cut[i][j] = tail[i * pt + j] >> defect;
            }
        }
        let q_rk = rank((0..n).flat_map(|i| cut[i][..t].iter().copied()));
        ensure!(
            q_rk == nt,
            "coupled conductors quotiented base block rank {q_rk} != {nt}"
        );
        for i in 0..pn {
            let ai = i / n;
            let ri = i % n;
            for j in 0..pt {
                let bj = j / t;
                let cj = j % t;
                let expected = if ai == bj { cut[ri][cj] } else { 0 };
                ensure!(
                    cut[i][j] == expected,
                    "coupled conductors quotient identity failed at ({i}, {j})"
                );
            }
        }
    }

    let d0 = rank(r.bits.iter().copied());
    let bonus = (d0 as i64) - (nt as i64) - (defect as i64);
    ensure!(
        bonus >= 0,
        "coupled conductors negative bonus {bonus} (d0={d0}, nt={nt}, defect={defect})"
    );

    Ok(Inspected {
        n,
        t,
        v,
        p_blocks,
        defect,
        d0,
        bonus,
        cut,
    })
}

/// Reconstruct all canonical restricted tensors for `(side, j)` in canonical
/// RREF annihilator order (matching `coupling.py:piece`).
pub fn restrictions_for_group(
    cut: &[Vec<u32>],
    n: usize,
    t: usize,
    p_blocks: usize,
    side: u8,
    j: usize,
) -> Result<Vec<TensorF2>> {
    ensure!(side <= 1, "coupled conductors invalid side {side}");
    let dim = if side == 0 { n } else { t };
    ensure!(
        j >= 1 && j < dim && dim <= MAX_N.max(MAX_T),
        "coupled conductors j={j} out of range 1..{dim}"
    );
    let count = subspace_count(dim, dim - j)?;
    ensure!(
        count <= MAX_SUBSPACES,
        "coupled conductors subspace count {count} exceeds {MAX_SUBSPACES}"
    );
    let pn = p_blocks
        .checked_mul(n)
        .context("coupled conductors P*n overflow")?;
    let pt = p_blocks
        .checked_mul(t)
        .context("coupled conductors P*t overflow")?;
    ensure!(
        cut.len() == pn && cut.iter().all(|row| row.len() == pt),
        "coupled conductors cut shape mismatch"
    );
    ensure!(
        pn <= MAX_DIM && pt <= MAX_DIM,
        "coupled conductors cut dimensions exceed {MAX_DIM}"
    );

    let planes = rref_subspaces(dim, dim - j)?;
    let unit_n: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
    let unit_t: Vec<u32> = (0..t).map(|i| 1u32 << i).collect();
    let mut out = Vec::with_capacity(planes.len());
    let mut row_acc = vec![0u32; pt];

    for basis in &planes {
        let xs: &[u32] = if side == 0 { basis } else { &unit_n };
        let ys: &[u32] = if side == 1 { basis } else { &unit_t };
        let expected_rows = xs.len() * p_blocks;
        let expected_cols = ys.len() * p_blocks;
        let expected_out = xs.len() * ys.len();
        let mut r_mat = Vec::with_capacity(expected_rows);
        for &x in xs {
            for a_blk in 0..p_blocks {
                let u = x << (n * a_blk);
                row_acc.fill(0);
                for ri in ones(u) {
                    let src = &cut[ri];
                    for (dst, &s) in row_acc.iter_mut().zip(src) {
                        *dst ^= s;
                    }
                }
                let mut row = Vec::with_capacity(expected_cols);
                for b_blk in 0..p_blocks {
                    let shift = t * b_blk;
                    for &y in ys {
                        row.push(apply_row(&row_acc, y << shift));
                    }
                }
                r_mat.push(row);
            }
        }
        let sub = canonicalize_matrix(&r_mat)?;
        ensure!(
            sub.dims == [expected_rows, expected_cols, expected_out],
            "coupled conductors restriction dims {:?} != [{expected_rows}, {expected_cols}, {expected_out}]",
            sub.dims
        );
        out.push(sub);
    }
    Ok(out)
}

#[inline]
fn div_ceil_i64(a: i64, b: i64) -> i64 {
    debug_assert!(b > 0);
    let q = a.div_euclid(b);
    let r = a.rem_euclid(b);
    if r == 0 { q } else { q + 1 }
}

/// §2.2 lower bound on `dim(U' Z)` for `dim(U') = s`, `dim(Z) = z`.
#[inline]
fn growth(s: i64, z: i64) -> i64 {
    if z <= 0 || s <= 0 {
        0
    } else if z == 1 {
        s
    } else if s == 1 {
        z
    } else {
        z + 2 * s - 3
    }
}

/// §3.1 support-price lower bound `J_*` and cost map `B[(side, j)]`.
pub fn support(
    n: i64,
    t: i64,
    v: i64,
    r: i64,
    child_bounds: &BTreeMap<(u8, u8), i64>,
) -> (BTreeMap<(u8, u8), i64>, i64) {
    let mut costs = BTreeMap::new();
    for (&(side, j), &lower) in child_bounds {
        let other = if side == 0 { t } else { n };
        costs.insert((side, j), r - lower - i64::from(j) * other);
    }
    let mut j_star: i64 = 0;
    for j in 1..n {
        let b_val = costs.get(&(0, j as u8)).copied().unwrap_or(i64::MAX / 4);
        if b_val >= v * j {
            break;
        }
        j_star = j;
    }
    // Point-flip: B[(0,1)] == v and B[(1,1)] < v traps all P second labels
    // into a single binary point on the right, impossible -> J_* = 1.
    if j_star == 0
        && costs.get(&(0, 1)).copied() == Some(v)
        && costs.get(&(1, 1)).copied().unwrap_or(v) < v
    {
        j_star = 1;
    }
    (costs, j_star)
}

/// Inherited `MovingProducts` three-map (`k = 3`) feasibility check.
fn star(m: i64, q: i64, p: i64, rho: i64, z: i64) -> bool {
    let t_lo = div_ceil_i64(q - rho, 2);
    let t_hi = rho.min(p - 2 * rho);
    if t_lo > t_hi {
        return false;
    }
    let z_cap = 3.min(z);
    for t in t_lo..=t_hi {
        if rho - t < z_cap {
            continue;
        }
        let loss = 2 * t - (q - rho);
        if p < 2 * rho + t + div_ceil_i64(m - z - rho, 2) {
            continue;
        }
        if z > 0 {
            let req = if z == 1 { 3 } else { 5 };
            if m - z - t + 2 * loss < req {
                continue;
            }
            if loss == 0 {
                let common = 3.max(9 + z - m);
                if common > rho || q > rho + 2 * (rho - common) {
                    continue;
                }
            }
        }
        return true;
    }
    false
}

/// §4 Split flattening & defect-space obstruction (signed arithmetic throughout).
fn high(n: i64, t: i64, v: i64, r: i64, z: i64, residue: i64) -> Option<&'static str> {
    let p_blocks = v + 1;
    if v < 2 || z == 0 || n * p_blocks * t <= r || residue > 1 {
        return None;
    }
    let allbad = growth(n - 1, z) > v * (t - 2);
    let denom = p_blocks.min(t) - 1;
    debug_assert!(denom >= 1);
    let required = div_ceil_i64(n * p_blocks * t - r, denom);
    if residue == 0 {
        if allbad {
            return Some("saturation");
        }
        if growth(n - 2, z) > v * (t - 3)
            && growth(n, z) > v * (t - 2)
            && growth(n - 1, z) > v * (t - 3)
            && r - p_blocks * (n - 1) * t < required
        {
            return Some("one-direction");
        }
        return None;
    }
    if !allbad {
        return None;
    }
    debug_assert!(n >= 3);
    if r - p_blocks * (n - 2) * t < required {
        return Some("one-defect-left");
    }
    if v == 2 && t >= 3 && growth(n - 2, z) > v * (t - 3) {
        let pure = r - p_blocks * (t - 2) * n < n * p_blocks * t - r;
        let full = r - p_blocks * (n - 1) * t < required;
        if pure && full {
            return Some("one-defect-right");
        }
    }
    None
}

/// §4.1 Square rank-cone obstruction (valid for any `J_* >= 1`, since a common
/// left factor contradicts `dim(U x) >= J_* + 1 >= 2` for `0 != x in D`).
fn rank_cone(n: i64, t: i64, v: i64, z: i64, j_star: i64, e: i64) -> bool {
    if n != t || j_star < 1 || e < 2 || z == 0 {
        return false;
    }
    if (2..n).any(|i| n - i + z - 1 <= v * (t - i)) {
        return false;
    }
    z > v && growth(n, z) > v * (t - 1)
}

#[inline]
fn griesmer(k: i64, d: i64) -> i64 {
    (0..k).map(|i| div_ceil_i64(d, 1i64 << i)).sum()
}

fn point_code(k: i64, t_dim: i64, l: i64, missing: i64) -> bool {
    let a = t_dim - missing;
    let b = k - missing;
    (a <= 0 || griesmer(k, a) <= l - missing) && (b <= 0 || griesmer(t_dim, b) <= l - missing)
}

/// §6 Binary shadow, Griesmer `point_code`, and `binary-triangle` (no `line_bound`).
fn binary_shadow(n: i64, t: i64, v: i64, ell: i64, f: i64, e: i64) -> Option<&'static str> {
    if v != 1 || e - f > 1 {
        return None;
    }
    if e == f {
        if !point_code(n, t, ell, ell - f) {
            return Some("binary-distance");
        }
        if e == ell
            && ell < n * t
            && (!point_code(n - 2, t, ell - 3, 0) || (t >= 3 && !point_code(n, t - 2, ell - 3, 0)))
        {
            return Some("binary-triangle");
        }
    } else if e == f + 1 && !point_code(n - 2, t, ell - 2, ell - e) {
        return Some("binary-quotient");
    }

    let h_tot = (1i64 << n) - 1;
    let a = (1i64 << (n - 1)) - 1;
    let b = (1i64 << (n - 2)) - 1;
    let q = ell - t;
    if f == e {
        if f * a > h_tot * q {
            return Some("binary-average");
        }
        let sq_lhs = f * a + f * (f - 1) * b;
        let sq_rhs = q * f * a;
        if sq_lhs > sq_rhs {
            return Some("binary-square");
        }
        if f < ell && sq_lhs == sq_rhs && q > 0 && h_tot * q - f * a < b * q {
            return Some("binary-span");
        }
        return None;
    }
    let b2 = (1i64 << (n - 3)) - 1;
    for c in 2..=q.min(e) {
        let outside = e - c;
        if b * c + b2 * outside > b * q {
            continue;
        }
        if b * c + a * outside > h_tot * q {
            continue;
        }
        return None;
    }
    Some("binary-line")
}

#[allow(clippy::too_many_arguments)]
fn explain(
    n: i64,
    t: i64,
    v: i64,
    r: i64,
    j_star: i64,
    z: i64,
    ell: i64,
    f: i64,
    e: i64,
) -> Option<&'static str> {
    if f == 0 && e != 0 {
        return Some("empty");
    }
    if f > 0 && e < f + j_star {
        return Some("support");
    }
    if e > t + 1 && z > v * (t - 2) && growth(n, z) > v * (t - 1) {
        return Some("width");
    }
    if e == f + 1 && j_star >= 1 {
        let line_cap = 2 * (t - div_ceil_i64(growth(n - 2, z), v));
        if e > line_cap {
            return Some("line-width");
        }
    }
    if rank_cone(n, t, v, z, j_star, e) {
        return Some("rank-cone");
    }
    if let Some(why) = binary_shadow(n, t, v, ell, f, e) {
        return Some(why);
    }
    if v == 1 && n == 3 && z > 0 && f == ell && ell < 6 * z {
        return Some("polar");
    }
    high(n, t, v, r, z, ell - v * e)
}

/// Evaluate all `(q, rho, p, z, f, e)` tuples in signed `i64` arithmetic.
/// If `collect_all` is false, stops at the first surviving tuple.
pub fn decide_detailed(
    n: usize,
    t: usize,
    v: usize,
    r_eff: i64,
    child_bounds: &BTreeMap<(u8, u8), i64>,
) -> Result<Decision> {
    let p_blocks = v.checked_add(1).context("coupled conductors P overflow")?;
    ensure!(
        (MIN_P..=MAX_P).contains(&p_blocks),
        "coupled conductors P={p_blocks} out of bounds"
    );
    let m_u = v.checked_mul(t).context("coupled conductors v*t overflow")?;
    ensure!(
        (MIN_N..=MAX_N).contains(&n)
            && (MIN_T..=MAX_T).contains(&t)
            && m_u <= MAX_M
            && m_u >= n,
        "coupled conductors (P={p_blocks}, n={n}, t={t}) out of bounds"
    );
    ensure!(
        r_eff <= MAX_CHILD_CAP as i64,
        "coupled conductors effective cap {r_eff} exceeds {MAX_CHILD_CAP}"
    );
    let n_i = n as i64;
    let t_i = t as i64;
    let v_i = v as i64;
    let m = v_i * t_i;
    let d = n_i * t_i;
    let k = n_i - 1;
    let mut reasons = BTreeMap::new();
    let (_, j_star) = support(n_i, t_i, v_i, r_eff, child_bounds);

    // Output span alone exceeds r_eff (covers cap < bonus as well as r_eff < d + m).
    let h = r_eff - d - m;
    if h < k {
        return Ok(Decision {
            unsat: true,
            rows: 0,
            loss: j_star,
            reasons,
            first_open: None,
        });
    }

    let c_n = n_i * (n_i + 1) / 2;
    let p_cap2 = k * (k - 1) / 2 * m;
    let q_hi = (k * m).min(h);
    let rho_lo = m.min(k);
    let mut rows = 0usize;

    for q in k..=q_hi {
        let g_cost = div_ceil_i64(0.max(k * m - q), v_i);
        let p_hi = (k * q).min(p_cap2).min(k * h - g_cost);
        let rho_hi = m.min(q);
        for rho in rho_lo..=rho_hi {
            if k == 1 && rho != q {
                continue;
            }
            let p_lo = (k - 1) * rho + div_ceil_i64((k - 2) * (q - rho), 2);
            if p_lo > p_hi {
                continue;
            }
            for p in p_lo..=p_hi {
                if k == 2 && (p > m.min(2 * q) || 2 * p - q < 2.min(m - p)) {
                    continue;
                }
                if rho == k && m > n_i && q != k {
                    continue;
                }
                if rho == k && m - 1 > v_i && (m > n_i || m + q < c_n) {
                    continue;
                }
                let slack = p - p_lo;
                for z in 0..=(m - rho) {
                    if k == 2 && (z != m - p || (z >= 4 && 2 * p - q < 3)) {
                        continue;
                    }
                    if k > 2 && m - rho - z > (k - 1) * slack {
                        continue;
                    }
                    if z > 0 && (c_n + z - 1 > m + q || m < growth(n_i, z)) {
                        continue;
                    }
                    if k == 3 && !star(m, q, p, rho, z) {
                        continue;
                    }
                    let lo = 0.max(d - k * h + p);
                    let hi = d.min((m + q) / v_i);
                    if lo > hi {
                        continue;
                    }
                    rows += 1;
                    let ell = m + q;
                    for f in lo..=hi {
                        for e in f..=hi {
                            if let Some(why) = explain(n_i, t_i, v_i, r_eff, j_star, z, ell, f, e)
                            {
                                *reasons.entry(why).or_insert(0) += 1;
                            } else {
                                return Ok(Decision {
                                    unsat: false,
                                    rows,
                                    loss: j_star,
                                    reasons,
                                    first_open: Some([q, rho, p, z, f, e]),
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(Decision {
        unsat: true,
        rows,
        loss: j_star,
        reasons,
        first_open: None,
    })
}

/// Fast UNSAT predicate: returns `Ok(true)` iff zero feasible 6-tuples remain.
pub fn decide(
    n: usize,
    t: usize,
    v: usize,
    r_eff: i64,
    child_bounds: &BTreeMap<(u8, u8), i64>,
) -> Result<bool> {
    Ok(decide_detailed(n, t, v, r_eff, child_bounds)?.unsat)
}

/// Full zero-trust verification of a `CoupledConductors` witness at `cap`,
/// recursively verifying every attached SDT v2 child `Step` via `check_child`.
pub fn verify(
    t_tensor: &TensorF2,
    cap: usize,
    w: &Witness,
    depth: usize,
    check_child: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<()> {
    ensure!(depth <= crate::MAX_DEPTH, "coupled conductors proof depth");
    ensure!(
        cap <= MAX_CHILD_CAP,
        "coupled conductors cap {cap} exceeds {MAX_CHILD_CAP}"
    );
    let p_blocks = usize::from(w.p_blocks);
    let n = usize::from(w.n);
    let t = usize::from(w.t);
    ensure!(
        w.groups.len() <= MAX_GROUPS,
        "coupled conductors too many child groups"
    );
    let info = inspect(t_tensor, w.perm, p_blocks, n, t, &w.a_masks, &w.b_masks)?;

    let mut seen_groups = BTreeSet::new();
    let mut child_bounds = BTreeMap::new();
    let mut cursor = 0usize;

    for group in &w.groups {
        ensure!(group.side <= 1, "coupled conductors invalid child side");
        let dim = if group.side == 0 { n } else { t };
        let j = usize::from(group.j);
        ensure!(j >= 1 && j < dim, "coupled conductors invalid child j={j}");
        ensure!(
            seen_groups.insert((group.side, group.j)),
            "coupled conductors duplicate child group ({}, {})",
            group.side,
            group.j
        );
        let lower = usize::from(group.lower);
        ensure!(
            lower >= 1 && lower <= MAX_CHILD_CAP,
            "coupled conductors invalid child lower {lower}"
        );
        let child_cap = lower - 1;
        let restrictions = restrictions_for_group(&info.cut, n, t, p_blocks, group.side, j)?;
        ensure!(
            !restrictions.is_empty(),
            "coupled conductors empty restriction family"
        );

        match &group.spec {
            ChildProofSpec::Shared => {
                ensure!(
                    cursor < w.children.len(),
                    "coupled conductors missing shared child proof"
                );
                let first = &restrictions[0];
                for other in &restrictions[1..] {
                    ensure!(
                        first == other,
                        "coupled conductors shared group ({}, {}) restriction mismatch",
                        group.side,
                        group.j
                    );
                }
                ensure!(
                    child_cap < first.bits.len(),
                    "coupled conductors child cap out of range"
                );
                check_child(first, child_cap, &w.children[cursor], depth + 1)?;
                cursor += 1;
            }
            ChildProofSpec::Explicit {
                num_proofs,
                plane_to_proof,
            } => {
                let np = usize::from(*num_proofs);
                ensure!(
                    np >= 1 && np <= MAX_TOTAL_PROOFS,
                    "coupled conductors explicit proof count {np} out of bounds"
                );
                ensure!(
                    cursor + np <= w.children.len(),
                    "coupled conductors missing explicit child proof"
                );
                ensure!(
                    plane_to_proof.len() == restrictions.len(),
                    "coupled conductors explicit mapping length mismatch"
                );
                let mut verified: Vec<Option<&TensorF2>> = vec![None; np];
                for (restricted, &pidx_u16) in restrictions.iter().zip(plane_to_proof) {
                    let pidx = usize::from(pidx_u16);
                    ensure!(pidx < np, "coupled conductors child proof index out of range");
                    if let Some(prev) = verified[pidx] {
                        ensure!(
                            prev == restricted,
                            "coupled conductors explicit shared proof tensor mismatch"
                        );
                    } else {
                        ensure!(
                            child_cap < restricted.bits.len(),
                            "coupled conductors child cap out of range"
                        );
                        check_child(restricted, child_cap, &w.children[cursor + pidx], depth + 1)?;
                        verified[pidx] = Some(restricted);
                    }
                }
                ensure!(
                    verified.iter().all(Option::is_some),
                    "coupled conductors unreferenced explicit child proof"
                );
                cursor += np;
            }
        }
        child_bounds.insert((group.side, group.j), lower as i64);
    }
    ensure!(
        cursor == w.children.len(),
        "coupled conductors surplus child proofs ({} != {cursor})",
        w.children.len()
    );

    let r_eff = (cap as i64) - info.bonus;
    let res = decide_detailed(n, t, info.v, r_eff, &child_bounds)?;
    ensure!(
        res.unsat,
        "coupled conductors open at cap={cap} (bonus={}, r_eff={r_eff}, P={p_blocks}, n={n}, t={t}, loss={}, first={:?})",
        info.bonus,
        res.loss,
        res.first_open
    );
    Ok(())
}

fn write_varint(out: &mut Vec<u8>, mut x: u32) -> Result<()> {
    let mut tmp = [0u8; 5];
    let mut k = 0usize;
    while x >= 128 {
        tmp[k] = (x as u8) | 128;
        k += 1;
        x >>= 7;
    }
    tmp[k] = x as u8;
    ensure!(
        out.len() + k + 1 <= MAX_BYTES,
        "coupled conductors metadata exceeds limit"
    );
    out.extend_from_slice(&tmp[..=k]);
    Ok(())
}

fn read_varint(buf: &mut &[u8], limit: u32) -> Result<u32> {
    let mut x = 0u64;
    for i in 0..5 {
        let (head, tail) = buf
            .split_at_checked(1)
            .context("truncated coupled conductors varint")?;
        *buf = tail;
        let b = head[0];
        x |= ((b & 127) as u64) << (7 * i);
        if b < 128 {
            ensure!(
                (i == 0 || b != 0) && x <= u64::from(limit),
                "bad coupled conductors varint"
            );
            return Ok(x as u32);
        }
    }
    bail!("oversized coupled conductors varint")
}

fn take<'a>(buf: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = buf
        .split_at_checked(n)
        .context("truncated coupled conductors metadata")?;
    *buf = tail;
    Ok(head)
}

impl Witness {
    pub fn pack_meta(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        let p_blocks = usize::from(self.p_blocks);
        let n = usize::from(self.n);
        let t = usize::from(self.t);
        ensure!(
            (MIN_P..=MAX_P).contains(&p_blocks),
            "coupled conductors P out of range"
        );
        let v = p_blocks - 1;
        let m = v.checked_mul(t).context("coupled conductors v*t overflow")?;
        ensure!(
            (MIN_N..=MAX_N).contains(&n)
                && (MIN_T..=MAX_T).contains(&t)
                && m <= MAX_M
                && m >= n,
            "coupled conductors dimensions out of range"
        );
        let pn = p_blocks * n;
        let pt = p_blocks * t;
        ensure!(
            self.a_masks.len() == pn && self.b_masks.len() == pt,
            "coupled conductors mask count mismatch"
        );
        ensure!(
            self.groups.len() <= MAX_GROUPS,
            "coupled conductors group count out of range"
        );

        let mut out = Vec::with_capacity(64 + pn + pt);
        out.extend_from_slice(&[WIRE_SCHEMA, self.p_blocks, self.n, self.t]);
        for &mask in &self.a_masks {
            ensure!(mask != 0, "coupled conductors zero left mask");
            write_varint(&mut out, mask)?;
        }
        for &mask in &self.b_masks {
            ensure!(mask != 0, "coupled conductors zero right mask");
            write_varint(&mut out, mask)?;
        }
        ensure!(
            out.len() + 1 <= MAX_BYTES,
            "coupled conductors metadata exceeds limit"
        );
        out.push(self.groups.len() as u8);

        let mut seen = BTreeSet::new();
        let mut total_proofs = 0usize;
        for group in &self.groups {
            ensure!(group.side <= 1, "coupled conductors invalid side");
            let dim = if group.side == 0 { n } else { t };
            let j = usize::from(group.j);
            ensure!(j >= 1 && j < dim, "coupled conductors invalid j");
            ensure!(
                seen.insert((group.side, group.j)),
                "coupled conductors duplicate child group"
            );
            let expected_planes = subspace_count(dim, dim - j)?;
            ensure!(
                expected_planes <= MAX_SUBSPACES,
                "coupled conductors subspace count exceeds {MAX_SUBSPACES}"
            );
            ensure!(
                group.lower >= 1 && usize::from(group.lower) <= MAX_CHILD_CAP,
                "coupled conductors invalid child lower"
            );
            ensure!(
                out.len() + 2 <= MAX_BYTES,
                "coupled conductors metadata exceeds limit"
            );
            out.push(group.side);
            out.push(group.j);
            write_varint(&mut out, u32::from(group.lower))?;
            match &group.spec {
                ChildProofSpec::Shared => {
                    ensure!(
                        out.len() + 1 <= MAX_BYTES,
                        "coupled conductors metadata exceeds limit"
                    );
                    out.push(0);
                    total_proofs += 1;
                }
                ChildProofSpec::Explicit {
                    num_proofs,
                    plane_to_proof,
                } => {
                    let np = usize::from(*num_proofs);
                    ensure!(
                        np >= 1 && np <= MAX_TOTAL_PROOFS && np <= expected_planes,
                        "coupled conductors explicit proof count out of range"
                    );
                    ensure!(
                        plane_to_proof.len() == expected_planes,
                        "coupled conductors explicit plane map length mismatch"
                    );
                    ensure!(
                        out.len() + 1 <= MAX_BYTES,
                        "coupled conductors metadata exceeds limit"
                    );
                    out.push(1);
                    write_varint(&mut out, u32::from(*num_proofs))?;
                    let mut used = vec![false; np];
                    for &pidx in plane_to_proof {
                        ensure!(
                            usize::from(pidx) < np,
                            "coupled conductors proof index out of range"
                        );
                        used[usize::from(pidx)] = true;
                        write_varint(&mut out, u32::from(pidx))?;
                    }
                    ensure!(
                        used.iter().all(|&u| u),
                        "coupled conductors unreferenced explicit proof"
                    );
                    total_proofs += np;
                }
            }
            ensure!(
                total_proofs <= MAX_TOTAL_PROOFS,
                "coupled conductors total proofs exceed {MAX_TOTAL_PROOFS}"
            );
        }
        ensure!(
            total_proofs == self.children.len(),
            "coupled conductors child proof count mismatch"
        );
        ensure!(
            out.len() <= MAX_BYTES,
            "coupled conductors metadata exceeds limit"
        );
        Ok(out)
    }

    pub fn unpack_meta(perm: [u8; 3], mut buf: &[u8]) -> Result<(WitnessMeta, usize)> {
        let _ = check_perm(perm)?;
        ensure!(buf.len() <= MAX_BYTES, "oversized coupled conductors metadata");
        let hdr = take(&mut buf, 4)?;
        ensure!(
            hdr[0] == WIRE_SCHEMA,
            "unsupported coupled conductors schema"
        );
        let p_blocks = hdr[1];
        let n_u8 = hdr[2];
        let t_u8 = hdr[3];
        let p_u = usize::from(p_blocks);
        let n = usize::from(n_u8);
        let t = usize::from(t_u8);
        ensure!(
            (MIN_P..=MAX_P).contains(&p_u),
            "coupled conductors P out of bounds"
        );
        let v = p_u - 1;
        let m = v.checked_mul(t).context("coupled conductors v*t overflow")?;
        ensure!(
            (MIN_N..=MAX_N).contains(&n)
                && (MIN_T..=MAX_T).contains(&t)
                && m <= MAX_M
                && m >= n,
            "coupled conductors dimensions out of bounds"
        );
        let pn = p_u * n;
        let pt = p_u * t;
        let mut a_masks = Vec::with_capacity(pn);
        for _ in 0..pn {
            let mask = read_varint(&mut buf, u32::MAX)?;
            ensure!(mask != 0, "coupled conductors zero left mask");
            a_masks.push(mask);
        }
        let mut b_masks = Vec::with_capacity(pt);
        for _ in 0..pt {
            let mask = read_varint(&mut buf, u32::MAX)?;
            ensure!(mask != 0, "coupled conductors zero right mask");
            b_masks.push(mask);
        }
        let num_groups = usize::from(take(&mut buf, 1)?[0]);
        ensure!(
            num_groups <= MAX_GROUPS,
            "coupled conductors group count out of bounds"
        );

        let mut seen = BTreeSet::new();
        let mut groups = Vec::with_capacity(num_groups);
        let mut total_proofs = 0usize;
        for _ in 0..num_groups {
            let pair = take(&mut buf, 2)?;
            let side = pair[0];
            let j_u8 = pair[1];
            ensure!(side <= 1, "coupled conductors invalid side");
            let dim = if side == 0 { n } else { t };
            let j = usize::from(j_u8);
            ensure!(j >= 1 && j < dim, "coupled conductors invalid j");
            ensure!(
                seen.insert((side, j_u8)),
                "coupled conductors duplicate child group"
            );
            let expected_planes = subspace_count(dim, dim - j)?;
            ensure!(
                expected_planes <= MAX_SUBSPACES,
                "coupled conductors subspace count exceeds {MAX_SUBSPACES}"
            );
            let lower = read_varint(&mut buf, MAX_CHILD_CAP as u32)? as u16;
            ensure!(lower >= 1, "coupled conductors child lower must be positive");
            let mode = take(&mut buf, 1)?[0];
            let spec = match mode {
                0 => {
                    total_proofs = total_proofs
                        .checked_add(1)
                        .context("coupled conductors proof count overflow")?;
                    ChildProofSpec::Shared
                }
                1 => {
                    let np = read_varint(&mut buf, MAX_TOTAL_PROOFS as u32)? as usize;
                    ensure!(
                        np >= 1 && np <= expected_planes,
                        "coupled conductors explicit proof count out of bounds"
                    );
                    total_proofs = total_proofs
                        .checked_add(np)
                        .context("coupled conductors proof count overflow")?;
                    let mut plane_to_proof = Vec::with_capacity(expected_planes);
                    let mut used = vec![false; np];
                    for _ in 0..expected_planes {
                        let pidx = read_varint(&mut buf, (np - 1) as u32)? as usize;
                        used[pidx] = true;
                        plane_to_proof.push(pidx as u16);
                    }
                    ensure!(
                        used.iter().all(|&u| u),
                        "coupled conductors unreferenced explicit proof"
                    );
                    ChildProofSpec::Explicit {
                        num_proofs: np as u16,
                        plane_to_proof,
                    }
                }
                _ => bail!("invalid coupled conductors child proof mode"),
            };
            ensure!(
                total_proofs <= MAX_TOTAL_PROOFS,
                "coupled conductors total proofs exceed {MAX_TOTAL_PROOFS}"
            );
            groups.push(ChildGroup {
                side,
                j: j_u8,
                lower,
                spec,
            });
        }
        ensure!(buf.is_empty(), "trailing coupled conductors metadata bytes");
        Ok((
            WitnessMeta {
                perm,
                p_blocks,
                n: n_u8,
                t: t_u8,
                a_masks,
                b_masks,
                groups,
            },
            total_proofs,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_arithmetic_and_point_flip_behave_safely() {
        // Negative B[(side, j)], negative r_eff, and negative line-width cap must never underflow.
        let mut ch = BTreeMap::new();
        ch.insert((0, 1), 20);
        ch.insert((1, 1), 22);
        let (costs, j_star) = support(3, 4, 2, 26, &ch);
        assert_eq!(costs[&(0, 1)], 2);
        assert_eq!(costs[&(1, 1)], 1);
        assert_eq!(j_star, 1); // point-flip!

        // Negative B[(0, 1)] and cap < bonus (r_eff < 0).
        let (costs_neg, j_neg) = support(3, 4, 2, 10, &ch);
        assert_eq!(costs_neg[&(0, 1)], -14);
        assert_eq!(j_neg, 1);
        assert!(decide(3, 4, 2, -5, &ch).unwrap());
        assert!(decide(3, 4, 2, 0, &ch).unwrap());

        // MM 3x3x4 cap=26 closes with right_lb=22, stays OPEN with right_lb=21.
        assert!(decide(3, 4, 2, 26, &ch).unwrap());
        ch.insert((1, 1), 21);
        assert!(!decide(3, 4, 2, 26, &ch).unwrap());

        // Negative line-width cap: z=10, n=4, t=4, v=2 -> growth(2,10)=11, ceil(11/2)=6, t-6=-2.
        assert_eq!(div_ceil_i64(-1, 2), 0);
        assert_eq!(div_ceil_i64(-2, 2), -1);
        assert_eq!(div_ceil_i64(11, 2), 6);
        assert_eq!(
            explain(4, 4, 2, 30, 1, 10, 12, 3, 4),
            Some("line-width")
        );

        // Negative r - P*(n-1)*t, r - P*(n-2)*t, r - P*(t-2)*n inside high().
        assert_eq!(high(3, 4, 2, 26, 4, 1), Some("one-defect-right"));
        assert_eq!(high(4, 4, 2, 31, 2, 0), Some("saturation"));
        assert_eq!(high(4, 4, 3, 36, 4, 1), Some("one-defect-left"));

        // rank_cone triggers for J_* >= 1 on square n = t = 4, v = 3, z = 6, e = 4.
        assert!(rank_cone(4, 4, 3, 6, 1, 4));
        assert!(rank_cone(4, 4, 3, 6, 3, 4));
        assert!(!rank_cone(4, 4, 3, 6, 0, 4));
        assert!(!rank_cone(4, 5, 3, 6, 3, 4));
    }

    #[test]
    fn binary_shadow_and_exact_tuples_match_reference() {
        // MM 2x4x5 (n=4, t=5, v=1): no line_bound, binary-distance / span / quotient still prune.
        assert_eq!(binary_shadow(4, 5, 1, 9, 9, 9), Some("binary-distance"));
        assert_eq!(binary_shadow(4, 5, 1, 9, 8, 8), Some("binary-span"));
        assert_eq!(binary_shadow(4, 5, 1, 9, 8, 9), Some("binary-quotient"));
        // binary-triangle triggers on exact stationary saturation rows.
        assert_eq!(binary_shadow(4, 4, 1, 8, 8, 8), Some("binary-triangle"));
        assert_eq!(binary_shadow(5, 5, 1, 12, 12, 12), Some("binary-triangle"));

        // Exact 6-bound verification against pure arithmetic from OPCODE44_AUDIT.
        let ch344 = BTreeMap::from([((0, 1), 26), ((0, 2), 20)]);
        assert!(decide(4, 4, 2, 31, &ch344).unwrap());
        assert!(!decide(4, 4, 2, 32, &ch344).unwrap());

        let ch345 = BTreeMap::from([((0, 1), 32), ((0, 2), 25)]);
        assert!(decide(4, 5, 2, 38, &ch345).unwrap());
        assert!(!decide(4, 5, 2, 39, &ch345).unwrap());

        let ch346 = BTreeMap::from([((0, 1), 38), ((0, 2), 30)]);
        assert!(decide(4, 6, 2, 45, &ch346).unwrap());
        assert!(!decide(4, 6, 2, 46, &ch346).unwrap());

        let ch355 = BTreeMap::from([((0, 1), 38), ((0, 2), 32), ((0, 3), 25)]);
        assert!(decide(5, 5, 2, 44, &ch355).unwrap());
        assert!(!decide(5, 5, 2, 45, &ch355).unwrap());

        let ch444 = BTreeMap::from([((0, 1), 31), ((0, 2), 26), ((0, 3), 16)]);
        assert!(decide(4, 4, 3, 36, &ch444).unwrap());
        assert!(!decide(4, 4, 3, 37, &ch444).unwrap());

        let ch555 = BTreeMap::from([((0, 1), 50), ((0, 2), 44), ((0, 3), 38), ((0, 4), 25)]);
        assert!(decide(5, 5, 4, 55, &ch555).unwrap());
        assert!(!decide(5, 5, 4, 56, &ch555).unwrap());
    }

    #[test]
    fn metadata_codec_rejects_bad_varints_duplicates_and_trailing_bytes() {
        let w = Witness {
            perm: [0, 2, 1],
            p_blocks: 3,
            n: 3,
            t: 2,
            a_masks: (0..9).map(|i| 1u32 << i).collect(),
            b_masks: (0..6).map(|i| 1u32 << i).collect(),
            groups: vec![ChildGroup {
                side: 0,
                j: 1,
                lower: 10,
                spec: ChildProofSpec::Shared,
            }],
            children: vec![Step::Flat(0)],
        };
        let meta = w.pack_meta().unwrap();
        let (decoded, count) = Witness::unpack_meta(w.perm, &meta).unwrap();
        assert_eq!(count, 1);
        assert_eq!(decoded.a_masks, w.a_masks);
        assert_eq!(decoded.groups, w.groups);

        let mut trailing = meta.clone();
        trailing.push(0);
        assert!(Witness::unpack_meta(w.perm, &trailing).is_err());
        assert!(Witness::unpack_meta(w.perm, &meta[..meta.len() - 1]).is_err());

        // Noncanonical varint at first a_mask (offset 4).
        let mut noncanon = meta.clone();
        noncanon[4] = 0x81;
        noncanon.insert(5, 0x00);
        assert!(Witness::unpack_meta(w.perm, &noncanon).is_err());

        // Duplicate (side, j) rejected.
        let mut dup = w.clone();
        dup.groups.push(dup.groups[0].clone());
        dup.children.push(Step::Flat(0));
        assert!(dup.pack_meta().is_err());

        // Explicit mapping round-trip and unreferenced proof rejection.
        let planes = subspace_count(3, 2).unwrap();
        let mut exp = w;
        exp.groups[0].spec = ChildProofSpec::Explicit {
            num_proofs: 2,
            plane_to_proof: (0..planes).map(|i| (i % 2) as u16).collect(),
        };
        exp.children.push(Step::Flat(0));
        let emeta = exp.pack_meta().unwrap();
        let (_, ecnt) = Witness::unpack_meta(exp.perm, &emeta).unwrap();
        assert_eq!(ecnt, 2);

        let mut unused = exp;
        unused.groups[0].spec = ChildProofSpec::Explicit {
            num_proofs: 2,
            plane_to_proof: vec![0; planes],
        };
        assert!(unused.pack_meta().is_err());
    }
}
