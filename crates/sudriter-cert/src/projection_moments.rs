//! Zero-trust verifier and wire codec for `ProjectionMoments` (SDT v2 opcode 45).
//!
//! Pure-leaf universal lower-bound rule over `F_2` for arbitrary binary
//! 3-tensors (`a, b, c in 1..=32`) across all 6 `S_3` axis permutations,
//! invariant under `GL(a) x GL(b) x GL(c)`. Zero child proofs are carried on
//! the wire: once `inspect()` verifies the matched-block rectangle quotient is
//! isomorphic to the canonical trilinear trace `tr(X B C)` of shape `(x, y, z)`,
//! every dominated sub-grid and punctured matrix subspace bound is derived
//! deterministically from `(x, y, z)` and `r_adj = cap - bonus`.
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[45, perm: u8 (0..=5), payload_len: varint, payload_bytes...]`
//! where `payload_bytes` encodes:
//!   `[x: u8 (2..=7), y: u8 (2..=7), z: u8 (2..=7), a_masks[y*x], b_masks[y*z]]`
//! with canonical nonzero varints and exact EOF.
use crate::{
    TensorF2, ones,
    output_transfer::{perm_from_index, perm_index},
    rank,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::HashMap;

pub const MAX_BYTES: usize = 1024;
pub const MAX_DIM: usize = 32;
pub const MIN_GRID: usize = 2;
pub const MAX_GRID: usize = 7;
pub const MAX_CAP: usize = 65_535;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub x: u8,
    pub y: u8,
    pub z: u8,
    pub a_masks: Vec<u32>,
    pub b_masks: Vec<u32>,
}

/// Verified quotiented rectangle extracted by [`inspect`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Inspected {
    pub x: usize,
    pub y: usize,
    pub z: usize,
    pub defect: usize,
    pub d0: usize,
    pub bonus: i128,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SlotReason {
    Empty,
    Mean { lhs: i128, rhs: i128 },
    Moment { pairmax: i128, lhs: i128, rhs: i128 },
    Open,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Decision {
    UnsatBonus,
    UnsatChild { lower: i128 },
    UnsatSlot {
        n: usize,
        a: usize,
        b: usize,
        reason: SlotReason,
    },
    Open,
}

impl Decision {
    pub fn is_unsat(&self) -> bool {
        !matches!(self, Self::Open)
    }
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

/// Validate the rectangle parameters, independent masks, error quotient `X`,
/// canonical `C_{ij}` bit positions, and output `bonus = d0 - x*z - defect`.
pub fn inspect(
    t_tensor: &TensorF2,
    perm: [u8; 3],
    x: usize,
    y: usize,
    z: usize,
    a_masks: &[u32],
    b_masks: &[u32],
) -> Result<Inspected> {
    t_tensor.validate()?;
    let perm_u = check_perm(perm)?;
    let r = t_tensor.permute(perm_u);
    let [a, b, c] = r.dims;
    ensure!(
        (1..=MAX_DIM).contains(&a) && (1..=MAX_DIM).contains(&b) && (1..=MAX_DIM).contains(&c),
        "projection moments oriented shape {a}x{b}x{c} out of bounds"
    );
    ensure!(
        (MIN_GRID..=MAX_GRID).contains(&x)
            && (MIN_GRID..=MAX_GRID).contains(&y)
            && (MIN_GRID..=MAX_GRID).contains(&z),
        "projection moments (x={x}, y={y}, z={z}) out of range {MIN_GRID}..={MAX_GRID}"
    );
    let yx = y.checked_mul(x).context("projection moments y*x overflow")?;
    let yz = y.checked_mul(z).context("projection moments y*z overflow")?;
    let xz = x.checked_mul(z).context("projection moments x*z overflow")?;
    ensure!(
        yx <= a && yz <= b && xz <= c,
        "projection moments grid ({x},{y},{z}) exceeds oriented shape {a}x{b}x{c}"
    );
    ensure!(
        a_masks.len() == yx && b_masks.len() == yz,
        "projection moments mask count mismatch"
    );
    ensure!(
        a_masks.iter().all(|&m| m != 0 && within_bits(m, a)),
        "projection moments invalid left mask"
    );
    ensure!(
        b_masks.iter().all(|&m| m != 0 && within_bits(m, b)),
        "projection moments invalid right mask"
    );
    ensure!(
        rank(a_masks.iter().copied()) == yx,
        "projection moments left masks not independent"
    );
    ensure!(
        rank(b_masks.iter().copied()) == yz,
        "projection moments right masks not independent"
    );

    // Evaluate cut[i][j] = T_r(a_masks[i], b_masks[j]).
    let mut row_buf = vec![0u32; b];
    let mut cut = Vec::with_capacity(yx * yz);
    for &am in a_masks {
        contract_left_row(&r.bits, b, am, &mut row_buf);
        for &bm in b_masks {
            cut.push(apply_row(&row_buf, bm));
        }
    }

    // Error space X = <cut[i][j] ^ ([i/x == j/z] * cut[i%x][j%z])>.
    let mut errors = Vec::with_capacity(yx * yz);
    for i in 0..yx {
        let bi = i / x;
        let ri = i % x;
        for j in 0..yz {
            let bj = j / z;
            let cj = j % z;
            let expected = if bi == bj { cut[ri * yz + cj] } else { 0 };
            errors.push(cut[i * yz + j] ^ expected);
        }
    }
    let defect = rank(errors.iter().copied());
    let err_len = errors.len();
    let (packed, cut_dim) = compact_outputs(errors.into_iter().chain(cut.into_iter()));
    ensure!(
        cut_dim == defect + xz,
        "projection moments base block not independent mod X (cut_dim={cut_dim}, defect={defect}, xz={xz})"
    );
    ensure!(
        defect < MAX_DIM,
        "projection moments defect {defect} out of bounds"
    );
    let tail = &packed[err_len..];
    for i in 0..yx {
        let bi = i / x;
        let ri = i % x;
        for j in 0..yz {
            let bj = j / z;
            let cj = j % z;
            let expected = if bi == bj { 1u32 << (ri * z + cj) } else { 0 };
            let got = tail[i * yz + j] >> defect;
            ensure!(
                got == expected,
                "projection moments quotient identity failed at ({i}, {j})"
            );
        }
    }

    let d0 = rank(r.bits.iter().copied());
    let bonus = (d0 as i128) - (xz as i128) - (defect as i128);
    ensure!(
        bonus >= 0,
        "projection moments negative bonus {bonus} (d0={d0}, xz={xz}, defect={defect})"
    );

    Ok(Inspected {
        x,
        y,
        z,
        defect,
        d0,
        bonus,
    })
}

#[inline]
pub fn order(x: usize, y: usize, z: usize) -> [usize; 3] {
    let mut s = [x, y, z];
    s.sort_unstable();
    s
}

#[inline]
fn div_ceil(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0);
    let q = a.div_euclid(b);
    let r = a.rem_euclid(b);
    if r == 0 { q } else { q + 1 }
}

/// Lower bound `G(n, z)` on `dim(U' Z)` for `dim(U') = n`, `dim(Z) = z`.
#[inline]
fn growth(n: i128, z: i128) -> i128 {
    if z == 0 || n == 0 {
        0
    } else if n == 1 {
        z
    } else if z == 1 {
        n
    } else {
        z + 2 * n - 3
    }
}

/// Exact Gaussian binomial coefficient `[a choose i]_2` using checked `i128`.
pub fn gaussian(a: usize, i: usize) -> Option<i128> {
    if i > a {
        return Some(0);
    }
    let k = i.min(a - i);
    if k == 0 {
        return Some(1);
    }
    if a >= 126 || k >= 126 {
        return None;
    }
    let pow_a = 1i128.checked_shl(a as u32)?;
    let pow_k = 1i128.checked_shl(k as u32)?;
    let mut num = 1i128;
    let mut den = 1i128;
    for j in 0..k {
        let pj = 1i128.checked_shl(j as u32)?;
        num = num.checked_mul(pow_a.checked_sub(pj)?)?;
        den = den.checked_mul(pow_k.checked_sub(pj)?)?;
    }
    if num.checked_rem(den)? != 0 {
        return None;
    }
    num.checked_div(den)
}

/// Exact count `N_j(a, b)` of binary `a x b` matrices of rank `j`.
pub fn number(a: usize, b: usize, j: usize) -> Option<i128> {
    if j > a.min(b) {
        return Some(0);
    }
    if b >= 126 {
        return None;
    }
    let pow_b = 1i128.checked_shl(b as u32)?;
    let mut acc = gaussian(a, j)?;
    for i in 0..j {
        let pi = 1i128.checked_shl(i as u32)?;
        acc = acc.checked_mul(pow_b.checked_sub(pi)?)?;
    }
    Some(acc)
}

/// Exact rank character `K_j(a, b, k)`: sum of `(-1)^<F, X>` over rank-`j`
/// matrices `X in M_{a,b}(F_2)` for a fixed rank-`k` matrix `F`.
pub fn character(a: usize, b: usize, j: usize, k: usize) -> Option<i128> {
    if j > a.min(b) {
        return Some(0);
    }
    if k > a {
        return Some(0);
    }
    let mut total = 0i128;
    for i in 0..=j {
        if i > a - k || j - i > a - i {
            continue;
        }
        let d = j - i;
        let sign = if d % 2 == 0 { 1i128 } else { -1i128 };
        let exp = d
            .checked_mul(d.saturating_sub(1))?
            .checked_div(2)?
            .checked_add(b.checked_mul(i)?)?;
        let exp_u32 = u32::try_from(exp).ok()?;
        if exp_u32 >= 126 {
            return None;
        }
        let pow = 1i128.checked_shl(exp_u32)?;
        let g1 = gaussian(a - k, i)?;
        let g2 = gaussian(a - i, d)?;
        let term = sign
            .checked_mul(pow)?
            .checked_mul(g1)?
            .checked_mul(g2)?;
        total = total.checked_add(term)?;
    }
    Some(total)
}

/// Upper bound on rank-`j` nonzero matrices inside a `d`-dim subspace of `M_{x,y}(F_2)`.
pub fn capacity(x: usize, y: usize, d: usize, j: usize) -> Option<i128> {
    if x.min(y) < j || d == 0 {
        return Some(0);
    }
    let xy = x.checked_mul(y)?;
    if d > xy {
        return None;
    }
    let h = xy - d;
    if h >= 126 || d >= 126 {
        return None;
    }
    let mut u = i128::MIN;
    for k in 1..=x.min(y) {
        u = u.max(character(x, y, j, k)?);
    }
    let pow_h = 1i128.checked_shl(h as u32)?;
    let pow_d_m1 = 1i128.checked_shl(d as u32)?.checked_sub(1)?;
    let num = number(x, y, j)?.checked_add(pow_h.checked_sub(1)?.checked_mul(u)?)?;
    Some(pow_d_m1.min(num.div_euclid(pow_h)))
}

#[inline]
fn griesmer(k: usize, d: i128) -> i128 {
    let mut sum = 0i128;
    for i in 0..k {
        let term = if i < 126 {
            div_ceil(d, 1i128 << i)
        } else if d > 0 {
            1
        } else {
            0
        };
        sum += term;
    }
    sum
}

/// Quadratic rank-1 / rank-`(n-1)` reverse-pair bound with pointwise minorant verification.
pub fn moment(n: usize, r: i128, maximum: i128) -> Option<(i128, i128)> {
    if n < 3 || r < 0 || r > MAX_CAP as i128 {
        return None;
    }
    let j = n - 1;
    let big_m = number(n, n, j)?;
    let n_i = n as i128;
    let c = n_i.checked_mul(n_i)?.checked_add(n_i)?;
    let mut low = i128::MAX;
    for k in 0..=n {
        low = low.min(character(n, n, j, k)?);
    }
    let scale = r.checked_sub(c)?.checked_add(2)?;
    if scale <= 0 {
        return None;
    }
    for w in 0..=r {
        let d = 0i128.max(c.checked_sub(w)?);
        let shift = u32::try_from(d / 2).ok()?;
        if shift >= 125 {
            return None;
        }
        let pairs = 1i128
            .checked_shl(shift)?
            .checked_mul(2 + (d % 2))?
            .checked_sub(2)?;
        let lhs_pt = scale.checked_mul(pairs)?;
        let rhs_pt = c.checked_sub(w)?.checked_mul(r.checked_sub(w)?)?;
        if lhs_pt < rhs_pt {
            return None;
        }
    }
    let t1 = 2i128
        .checked_mul(c)?
        .checked_sub(r)?
        .checked_mul(r)?
        .checked_mul(big_m)?;
    let t2 = r.checked_mul(big_m)?;
    let t3 = 2i128
        .checked_mul(c)?
        .checked_mul(r)?
        .checked_add(r.checked_mul(r.checked_sub(1)?)?)?
        .checked_mul(low)?;
    let lhs = t1.checked_add(t2)?.checked_add(t3)?;
    let rhs = 4i128
        .checked_mul(scale)?
        .checked_mul(number(n, n, 1)?)?
        .checked_mul(maximum)?;
    Some((lhs, rhs))
}

fn unique_perms(ds: [usize; 3]) -> Vec<[usize; 3]> {
    const ALL: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut out: Vec<[usize; 3]> = ALL.iter().map(|p| [ds[p[0]], ds[p[1]], ds[p[2]]]).collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn star(m: i128, q: i128, p: i128, rho: i128, z: i128) -> bool {
    let t_lo = div_ceil(q - rho, 2);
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
        if p < 2 * rho + t + div_ceil(m - z - rho, 2) {
            continue;
        }
        if z > 0 {
            let req = if z == 1 { 3 } else { 5 };
            if m - z - t + 2 * loss < req {
                continue;
            }
            if loss == 0 {
                let common = 3.max(10 + z - 1 - m);
                if common > rho || q > rho + 2 * (rho - common) {
                    continue;
                }
            }
        }
        return true;
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn pressure(
    n: i128,
    t: i128,
    v: i128,
    q: i128,
    rho: i128,
    z: i128,
    f: i128,
    e: i128,
    j_star: i128,
    r: i128,
) -> bool {
    let big_r = v * t + q - v * e;
    // §4.1 Projective incidence (Segre)
    if e <= n + t - 2 && e + big_r < n + t + v - 2 {
        return true;
    }
    // §4.2 Common kernel at minimum growth
    if j_star > 0 && j_star < n - 1 && f > 0 && e == f + j_star && big_r < v * t {
        return true;
    }
    // §4.3 Two generic rows
    let mut two_row_ok = false;
    let i_hi = t.min(e);
    for i in 0..=i_hi {
        let j_hi = (2 * i).min(e);
        for j in i..=j_hi {
            let a_val = v * t - v * i;
            let b_val = v * t + rho - v * j;
            if 0 <= a_val && a_val <= b_val && b_val <= big_r {
                two_row_ok = true;
                break;
            }
        }
        if two_row_ok {
            break;
        }
    }
    if !two_row_ok {
        return true;
    }
    // §4.4 Singular conductor pencil with proportional-invertible guard
    if n == t && z >= 2 && big_r < n + v - 2 && (z > v || r < n * (z * t + v + 1 - z)) {
        return true;
    }
    false
}

#[inline]
fn for_each_profile(
    n: i128,
    b: i128,
    v: i128,
    m: i128,
    r: i128,
    mut f: impl FnMut(i128, i128, i128, i128, i128, i128) -> bool,
) -> bool {
    debug_assert!(n >= 3 && b > 0 && v > 0 && 1 <= m && m <= v * b);
    let k = n - 1;
    let d = n * b;
    let h = r - d - m;
    let q_hi = (k * m).min(h);
    let rho_lo = m.min(k);
    let c_n = n * (n + 1) / 2;
    for q in k..=q_hi {
        let rho_hi = m.min(q);
        for rho in rho_lo..=rho_hi {
            if rho == k && m > n && m - 1 > v {
                continue;
            }
            for z in 0..=(m - rho) {
                if z > 0 && (c_n + z - 1 > m + q || growth(n, z) > m) {
                    continue;
                }
                let p = (k - 1) * rho
                    + div_ceil((k - 2) * (q - rho), 2)
                    + div_ceil(m - rho - z, k - 1);
                if k == 2 && z >= 4 && 2 * p - q < 3 {
                    continue;
                }
                let lo = 0.max(d - k * h + p);
                let hi = d.min((m + q + n * (v * b - m)).div_euclid(v));
                if lo <= hi && f(q, rho, p, z, lo, hi) {
                    return true;
                }
            }
        }
    }
    false
}

fn filtered(n: i128, t: i128, v: i128, r: i128, l_bounds: &[i128]) -> bool {
    let mut j_star = 0i128;
    for (idx, &c) in l_bounds.iter().enumerate() {
        let j = (idx + 1) as i128;
        if r >= c + j * t + v * j {
            break;
        }
        j_star = j;
    }
    let hit_open = for_each_profile(n, t, v, v * t, r, |q, rho, mut p, z, mut lo, hi| {
        if v == 1 && t == n && rho == n - 1 && t - 1 > v && t + q < n * (n + 1) / 2 {
            return false;
        }
        if v == 1 && n == 4 && t >= n {
            let h = r - n * t - t;
            while p <= 3 * h && !star(t, q, p, rho, z) {
                p += 1;
            }
            // Explicit guard so lo cannot be accepted when no valid p <= 3*h exists.
            if p > 3 * h {
                return false;
            }
            lo = 0.max(n * t - 3 * h + p);
        }
        for f in lo..=hi {
            if f == 0 {
                let e = 0;
                if v >= 2
                    && n * (v + 1) * t > r
                    && v * t + q == v * e
                    && growth(n - 1, z) > v * (t - 2)
                {
                    continue;
                }
                if pressure(n, t, v, q, rho, z, f, e, j_star, r) {
                    continue;
                }
                return true;
            }
            for e in (f + j_star)..=hi {
                if v >= 2
                    && n * (v + 1) * t > r
                    && v * t + q == v * e
                    && growth(n - 1, z) > v * (t - 2)
                {
                    continue;
                }
                if pressure(n, t, v, q, rho, z, f, e, j_star, r) {
                    continue;
                }
                return true;
            }
        }
        false
    });
    !hit_open
}

/// Memoized deterministic engine for §§3–6 of `bounds.py`.
#[derive(Default)]
pub struct Checker {
    grid_cache: HashMap<[usize; 3], i128>,
    jet_cache: HashMap<(usize, usize, usize, usize, i128), i128>,
    cost_cache: HashMap<(usize, usize, usize, usize), i128>,
    any_span_cache: HashMap<(usize, usize, usize, usize), i128>,
    supported_cache: HashMap<(usize, usize, usize, i128, i128), usize>,
    pivots_cache: HashMap<(usize, usize, usize, i128, i128, usize, usize), i128>,
    cap_cache: HashMap<(usize, usize, usize, usize), Option<i128>>,
}

impl Checker {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn grid(&mut self, ds: [usize; 3]) -> i128 {
        if let Some(&v) = self.grid_cache.get(&ds) {
            return v;
        }
        let [x, y, z] = ds;
        debug_assert!(1 <= x && x <= y && y <= z && z <= MAX_GRID);
        let mut lower = (y * z) as i128;
        let limit = (x * y * z) as i128;
        for [n, t, a] in unique_perms(ds) {
            if n < 3 || a < 2 {
                continue;
            }
            let l_bounds: Vec<i128> = (1..n).map(|j| self.grid(order(n - j, t, a))).collect();
            let mut r = lower;
            while r < limit && filtered(n as i128, t as i128, (a - 1) as i128, r, &l_bounds) {
                r += 1;
            }
            if r > lower {
                lower = r;
            }
        }
        self.grid_cache.insert(ds, lower);
        lower
    }

    pub fn jet(&mut self, n: usize, a: usize, b: usize, d: usize, price: i128) -> i128 {
        let key = (n, a, b, d, price);
        if let Some(&v) = self.jet_cache.get(&key) {
            return v;
        }
        let m = (d as i128) - (b as i128);
        let ans = if n < 3 || m <= 0 || a < 2 {
            0
        } else {
            let n_i = n as i128;
            let b_i = b as i128;
            let v_i = (a - 1) as i128;
            let start = n_i * b_i + m + n_i - 1;
            let limit = n_i * (a as i128) * b_i;
            let mut found = limit;
            for r in start..=limit {
                if for_each_profile(n_i, b_i, v_i, m, r, |_, _, _, _, lo, hi| {
                    lo == 0 || lo + price <= hi
                }) {
                    found = r;
                    break;
                }
            }
            found
        };
        self.jet_cache.insert(key, ans);
        ans
    }

    pub fn any_span(&mut self, n: usize, a: usize, b: usize, d: usize) -> i128 {
        if d == 0 {
            return 0;
        }
        let key = (n, a, b, d);
        if let Some(&v) = self.any_span_cache.get(&key) {
            return v;
        }
        let mut best = i128::MAX;
        for x in 1..=a {
            for y in 1..=b {
                if d <= x * y {
                    best = best.min(self.cost(n, x, y, d));
                }
            }
        }
        self.any_span_cache.insert(key, best);
        best
    }

    pub fn cost(&mut self, n: usize, a: usize, b: usize, d: usize) -> i128 {
        if a > b {
            return self.cost(n, b, a, d);
        }
        let key = (n, a, b, d);
        if let Some(&v) = self.cost_cache.get(&key) {
            return v;
        }
        debug_assert!(1 <= d && d <= a * b && n > 0);
        let defect = a * b - d;
        let mut base = (d as i128)
            .max((b * n) as i128)
            .max(self.jet(n, a, b, d, 0))
            .max(self.jet(n, b, a, d, 0));
        let ans = if defect == 0 {
            base.max(self.grid(order(n, a, b)))
        } else {
            if n > 1 {
                base = base.max((b as i128) + self.any_span(n - 1, a, b, d));
            }
            if defect == 1 && a >= 2 && n >= 3 {
                let rank_one = (n as i128)
                    + self
                        .grid(order(n, a - 1, b))
                        .max(self.grid(order(n, a, b - 1)));
                let l_prev = self.any_span(n - 1, a, b, d);
                let h1 = self.jet(n, a, b, d, 1).min(l_prev + (b as i128) + (a as i128) - 1);
                let h2 = self.jet(n, b, a, d, 1).min(l_prev + (a as i128) + (b as i128) - 1);
                base = base.max(rank_one.min(h1.max(h2)));
            }
            base
        };
        self.cost_cache.insert(key, ans);
        ans
    }

    fn cap_cached(&mut self, x: usize, y: usize, d: usize, j: usize) -> Option<i128> {
        let key = (x, y, d, j);
        if let Some(&v) = self.cap_cache.get(&key) {
            return v;
        }
        let v = capacity(x, y, d, j);
        self.cap_cache.insert(key, v);
        v
    }

    /// Never early-break: `any_span` is not guaranteed monotone in `d`.
    fn supported(&mut self, n: usize, a: usize, b: usize, w: i128, floor: i128) -> usize {
        if b == 0 {
            return 0;
        }
        let key = (n, a, b, w, floor);
        if let Some(&v) = self.supported_cache.get(&key) {
            return v;
        }
        let mut best = 0usize;
        for d in 0..=(a * b) {
            if griesmer(d, floor) <= w && self.any_span(n, a, b, d) <= w {
                best = d;
            }
        }
        self.supported_cache.insert(key, best);
        best
    }

    #[allow(clippy::too_many_arguments)]
    fn pivots(
        &mut self,
        n: usize,
        a: usize,
        b: usize,
        w: i128,
        m: i128,
        x: usize,
        y: usize,
    ) -> i128 {
        let key = (n, a, b, w, m, x, y);
        if let Some(&v) = self.pivots_cache.get(&key) {
            return v;
        }
        let u = b - x;
        let v = n - y;
        let floor_a = if u == 1 { m } else { (2 * (n as i128)).min(m) };
        let mut floor_c = if b == n { m } else { b as i128 };
        if v > 1 {
            floor_c = (2 * (b as i128)).min(floor_c);
        }
        let au = (a * u) as i128;
        let av = (a * v) as i128;
        let loss_a_w = self.supported(n, a, u, w, floor_a) as i128;
        let l_cap = if w < 2 * floor_a { 1 } else { au };
        let l_piv = au - l_cap.min(loss_a_w);
        let r_piv = av - (self.supported(b, a, v, w, floor_c) as i128);
        let opt1 = l_piv + av - (self.supported(b, a, v, w + l_piv, floor_c) as i128);
        let opt2 = r_piv + au - (self.supported(n, a, u, w + r_piv, floor_a) as i128);
        let ans = opt1.max(opt2);
        self.pivots_cache.insert(key, ans);
        ans
    }

    fn options(
        &mut self,
        n: usize,
        a: usize,
        b: usize,
        w: i128,
        r: i128,
        m: i128,
    ) -> Vec<(usize, usize, usize)> {
        let nb = (n * b) as i128;
        let mut out = Vec::new();
        for x in 0..b {
            for y in 0..=n {
                if (x == 0) != (y == 0) || ((x * y) as i128) < nb - w {
                    continue;
                }
                let budget = r - w - self.pivots(n, a, b, w, m, x, y);
                if budget < 0 {
                    continue;
                }
                let d_min = 0i128.max(nb - w).max(i128::from(x != 0)) as usize;
                for d in d_min..=(x * y) {
                    if x == 0 || self.cost(a, x, y, d) <= budget {
                        out.push((d, x, y));
                    }
                }
            }
        }
        out
    }

    fn spectrum(&mut self, n: usize, a: usize, b: usize, r: i128) -> Option<(bool, i128, i128)> {
        let mut m = n as i128;
        let req_base = ((a + b - 1) * n) as i128;
        loop {
            let mut min_w: Option<i128> = None;
            let mut pairmax = 0i128;
            for w in m..=r {
                let cols0 = self.options(n, a, b, w, r, m);
                if cols0.is_empty() {
                    continue;
                }
                let cols1_owned;
                let cols1 = if a == b {
                    &cols0
                } else {
                    cols1_owned = self.options(n, b, a, w, r, m);
                    if cols1_owned.is_empty() {
                        continue;
                    }
                    &cols1_owned
                };
                let d0_max = cols0.iter().map(|t| t.0).max().unwrap();
                let d1_max = cols1.iter().map(|t| t.0).max().unwrap();
                let req = req_base.checked_sub(w)?;
                if ((d0_max + d1_max) as i128) < req {
                    continue;
                }
                let mut c0_max = i128::MIN;
                for &(d, x, y) in &cols0 {
                    if ((d + d1_max) as i128) >= req {
                        c0_max = c0_max.max(self.cap_cached(x, y, d, b - 1)?);
                    }
                }
                let mut c1_max = i128::MIN;
                for &(d, x, y) in cols1 {
                    if ((d + d0_max) as i128) >= req {
                        c1_max = c1_max.max(self.cap_cached(x, y, d, a - 1)?);
                    }
                }
                if min_w.is_none() {
                    min_w = Some(w);
                }
                pairmax = pairmax.max(c0_max.checked_add(c1_max)?);
            }
            let Some(first_w) = min_w else {
                return Some((true, 0, 0));
            };
            if m == first_w {
                return Some((false, first_w, pairmax));
            }
            m = first_w;
        }
    }

    fn slot(&mut self, n: usize, a: usize, b: usize, r: i128) -> Option<SlotReason> {
        let (empty, min_w, pairmax) = self.spectrum(n, a, b, r)?;
        if empty {
            return Some(SlotReason::Empty);
        }
        let n1 = number(a, b, 1)?;
        let mut activation = i128::MIN;
        for k in 1..=a.min(b) {
            let diff = n1.checked_sub(character(a, b, 1, k)?)?;
            activation = activation.max(diff.div_euclid(2));
        }
        let lhs = min_w.checked_mul(n1)?;
        let rhs = r.checked_mul(activation)?;
        if lhs > rhs {
            return Some(SlotReason::Mean { lhs, rhs });
        }
        if n == a && a == b && n >= 3
            && let Some((mlhs, mrhs)) = moment(n, r, pairmax)
            && mlhs > mrhs
        {
            return Some(SlotReason::Moment {
                pairmax,
                lhs: mlhs,
                rhs: mrhs,
            });
        }
        Some(SlotReason::Open)
    }

    pub fn decide(&mut self, ds: [usize; 3], r: i128) -> Result<Decision> {
        ensure!(
            1 <= ds[0] && ds[0] <= ds[1] && ds[1] <= ds[2] && ds[2] <= MAX_GRID,
            "projection moments sorted dims {ds:?} out of bounds"
        );
        if r < 0 {
            return Ok(Decision::UnsatBonus);
        }
        let l_grid = self.grid(ds);
        if r < l_grid {
            return Ok(Decision::UnsatChild { lower: l_grid });
        }
        if r >= (ds[0] * ds[1] * ds[2]) as i128 {
            return Ok(Decision::Open);
        }
        let mut perms = unique_perms(ds);
        perms.reverse();
        for [n, a, b] in perms {
            if a.min(b) < 2 || a > b {
                continue;
            }
            let Some(reason) = self.slot(n, a, b, r) else {
                // Fail closed on arithmetic overflow.
                continue;
            };
            if reason != SlotReason::Open {
                return Ok(Decision::UnsatSlot { n, a, b, reason });
            }
        }
        Ok(Decision::Open)
    }
}

/// Convenience one-shot decision function for sorted `(ds[0] <= ds[1] <= ds[2])`.
pub fn decide(ds: [usize; 3], r: i128) -> Result<Decision> {
    Checker::new().decide(ds, r)
}

/// Full zero-trust verification of a pure-leaf `ProjectionMoments` witness at `cap`.
pub fn verify(t_tensor: &TensorF2, cap: usize, w: &Witness) -> Result<()> {
    ensure!(
        cap <= MAX_CAP,
        "projection moments cap {cap} exceeds {MAX_CAP}"
    );
    let x = usize::from(w.x);
    let y = usize::from(w.y);
    let z = usize::from(w.z);
    let info = inspect(t_tensor, w.perm, x, y, z, &w.a_masks, &w.b_masks)?;

    // Hardening #1: cap < bonus yields an immediate sound UNSAT.
    let Some(r_adj) = i128::from(cap as u64)
        .checked_sub(info.bonus)
        .filter(|&r| r >= 0)
    else {
        return Ok(());
    };

    let ds = order(info.x, info.y, info.z);
    let decision = decide(ds, r_adj)?;
    ensure!(
        decision.is_unsat(),
        "projection moments open at cap={cap} (bonus={}, r_adj={r_adj}, ds={ds:?})",
        info.bonus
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
        "projection moments payload exceeds limit"
    );
    out.extend_from_slice(&tmp[..=k]);
    Ok(())
}

fn read_varint(buf: &mut &[u8], limit: u32) -> Result<u32> {
    let mut x = 0u64;
    for i in 0..5 {
        let (head, tail) = buf
            .split_at_checked(1)
            .context("truncated projection moments varint")?;
        *buf = tail;
        let b = head[0];
        x |= ((b & 127) as u64) << (7 * i);
        if b < 128 {
            ensure!(
                (i == 0 || b != 0) && x <= u64::from(limit),
                "bad projection moments varint"
            );
            return Ok(x as u32);
        }
    }
    bail!("oversized projection moments varint")
}

fn take<'a>(buf: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = buf
        .split_at_checked(n)
        .context("truncated projection moments payload")?;
    *buf = tail;
    Ok(head)
}

impl Witness {
    pub fn pack(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        let x = usize::from(self.x);
        let y = usize::from(self.y);
        let z = usize::from(self.z);
        ensure!(
            (MIN_GRID..=MAX_GRID).contains(&x)
                && (MIN_GRID..=MAX_GRID).contains(&y)
                && (MIN_GRID..=MAX_GRID).contains(&z),
            "projection moments (x={x}, y={y}, z={z}) out of range {MIN_GRID}..={MAX_GRID}"
        );
        let yx = y * x;
        let yz = y * z;
        ensure!(
            self.a_masks.len() == yx && self.b_masks.len() == yz,
            "projection moments mask count mismatch"
        );
        let mut out = Vec::with_capacity(3 + yx + yz);
        out.extend_from_slice(&[self.x, self.y, self.z]);
        for &m in &self.a_masks {
            ensure!(m != 0, "projection moments zero left mask");
            write_varint(&mut out, m)?;
        }
        for &m in &self.b_masks {
            ensure!(m != 0, "projection moments zero right mask");
            write_varint(&mut out, m)?;
        }
        ensure!(
            out.len() <= MAX_BYTES,
            "projection moments payload exceeds limit"
        );
        Ok(out)
    }

    pub fn unpack(perm: [u8; 3], mut buf: &[u8]) -> Result<Box<Self>> {
        let _ = check_perm(perm)?;
        ensure!(buf.len() <= MAX_BYTES, "oversized projection moments payload");
        let hdr = take(&mut buf, 3)?;
        let (x_u8, y_u8, z_u8) = (hdr[0], hdr[1], hdr[2]);
        let x = usize::from(x_u8);
        let y = usize::from(y_u8);
        let z = usize::from(z_u8);
        ensure!(
            (MIN_GRID..=MAX_GRID).contains(&x)
                && (MIN_GRID..=MAX_GRID).contains(&y)
                && (MIN_GRID..=MAX_GRID).contains(&z),
            "projection moments (x={x}, y={y}, z={z}) out of range {MIN_GRID}..={MAX_GRID}"
        );
        let yx = y * x;
        let yz = y * z;
        let mut a_masks = Vec::with_capacity(yx);
        for _ in 0..yx {
            let m = read_varint(&mut buf, u32::MAX)?;
            ensure!(m != 0, "projection moments zero left mask");
            a_masks.push(m);
        }
        let mut b_masks = Vec::with_capacity(yz);
        for _ in 0..yz {
            let m = read_varint(&mut buf, u32::MAX)?;
            ensure!(m != 0, "projection moments zero right mask");
            b_masks.push(m);
        }
        ensure!(buf.is_empty(), "trailing projection moments payload bytes");
        Ok(Box::new(Self {
            perm,
            x: x_u8,
            y: y_u8,
            z: z_u8,
            a_masks,
            b_masks,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute_force_counts(a: usize, b: usize) -> (Vec<i128>, Vec<Vec<i128>>) {
        let total = 1usize << (a * b);
        let mut count = vec![0i128; a.min(b) + 1];
        let mut mats = Vec::with_capacity(total);
        for bits in 0..total {
            let mut rows = vec![0u32; a];
            for r in 0..a {
                rows[r] = ((bits >> (r * b)) & ((1 << b) - 1)) as u32;
            }
            let rk = rank(rows.into_iter());
            count[rk] += 1;
            mats.push((bits, rk));
        }
        let mut chars = vec![vec![0i128; a.min(b) + 1]; a.min(b) + 1];
        for k in 0..=a.min(b) {
            // Canonical rank-k matrix: diagonal I_k.
            let mut f_bits = 0usize;
            for i in 0..k {
                f_bits |= 1usize << (i * b + i);
            }
            for &(x_bits, j) in &mats {
                let inner = (f_bits & x_bits).count_ones() % 2;
                chars[j][k] += if inner == 0 { 1 } else { -1 };
            }
        }
        (count, chars)
    }

    #[test]
    fn characters_and_numbers_match_brute_force_and_transpose_symmetry() {
        for (a, b) in [(2, 2), (2, 3), (3, 2), (3, 3), (3, 4)] {
            let (cnt, ch) = brute_force_counts(a, b);
            for j in 0..=a.min(b) {
                assert_eq!(
                    number(a, b, j).unwrap(),
                    cnt[j],
                    "N_{j}({a},{b}) mismatch"
                );
                for k in 0..=a.min(b) {
                    let got = character(a, b, j, k).unwrap();
                    assert_eq!(got, ch[j][k], "K_{j}({a},{b},{k}) mismatch");
                    assert_eq!(
                        got,
                        character(b, a, j, k).unwrap(),
                        "transpose symmetry failed for ({a},{b},{j},{k})"
                    );
                }
            }
        }
        // Check worst-case capacity numerator for 7x7 fits cleanly in i128 without overflow.
        for x in 1..=7 {
            for y in 1..=7 {
                for j in 1..=x.min(y) {
                    for d in 1..=(x * y) {
                        assert!(capacity(x, y, d, j).is_some());
                    }
                }
            }
        }
        // Worst-case moment check for n = 7 fits cleanly in i128.
        let _ = moment(7, 343, 1_000_000);
        // Check non-negativity of capacity numerator even at min(x, y) == 1.
        assert_eq!(capacity(1, 5, 3, 1).unwrap(), 7);
    }

    #[test]
    fn exact_decision_table_matches_astra_round4b() {
        let mut checker = Checker::new();
        for (ds, unsat_cap, open_cap) in [
            ([3, 5, 5], 45, 46),
            ([4, 4, 4], 38, 39),
            ([4, 4, 5], 44, 45),
            ([4, 5, 5], 52, 53),
            ([5, 5, 5], 58, 59),
            ([4, 4, 6], 52, 53),
            ([5, 5, 6], 68, 69),
            // Existing/control bounds from ASTRA report
            ([3, 4, 4], 31, 32),
            ([3, 4, 5], 38, 39),
            ([2, 4, 5], 31, 32),
            ([3, 3, 3], 19, 20),
            ([3, 3, 4], 25, 26),
        ] {
            assert!(
                checker.decide(ds, unsat_cap).unwrap().is_unsat(),
                "{ds:?} must be UNSAT at {unsat_cap}"
            );
            assert!(
                !checker.decide(ds, open_cap).unwrap().is_unsat(),
                "{ds:?} must be OPEN at {open_cap}"
            );
        }
        // Multi-cap sweeps on MM 4x4x4 and MM 5x5x5.
        for cap in 36..=38 {
            assert!(checker.decide([4, 4, 4], cap).unwrap().is_unsat());
        }
        for cap in 55..=58 {
            assert!(checker.decide([5, 5, 5], cap).unwrap().is_unsat());
        }
        // Check benign non-monotonicity safety of supported().
        assert_eq!(checker.any_span(2, 2, 2, 3), 5);
        assert_eq!(checker.any_span(2, 2, 2, 4), 4);
        assert_eq!(checker.supported(2, 2, 2, 5, 2), 4);
        // Negative r_adj (cap < bonus) returns immediate UnsatBonus.
        assert_eq!(checker.decide([4, 4, 4], -3).unwrap(), Decision::UnsatBonus);
    }

    #[test]
    fn wire_codec_rejects_bad_varints_trailing_and_out_of_range() {
        let w = Witness {
            perm: [0, 2, 1],
            x: 2,
            y: 3,
            z: 2,
            a_masks: (0..6).map(|i| 1u32 << i).collect(),
            b_masks: (0..6).map(|i| 1u32 << i).collect(),
        };
        let buf = w.pack().unwrap();
        let dec = Witness::unpack(w.perm, &buf).unwrap();
        assert_eq!(*dec, w);

        let mut trailing = buf.clone();
        trailing.push(0);
        assert!(Witness::unpack(w.perm, &trailing).is_err());
        assert!(Witness::unpack(w.perm, &buf[..buf.len() - 1]).is_err());

        // Non-canonical varint at first a_mask (offset 3).
        let mut noncanon = buf.clone();
        noncanon[3] = 0x81;
        noncanon.insert(4, 0x00);
        assert!(Witness::unpack(w.perm, &noncanon).is_err());

        // Zero mask rejected.
        let mut zero_m = w.clone();
        zero_m.a_masks[0] = 0;
        assert!(zero_m.pack().is_err());

        // Out-of-range x/y/z rejected.
        for bad in [(1, 2, 2), (2, 8, 2), (2, 2, 1), (8, 2, 2)] {
            let mut bw = w.clone();
            bw.x = bad.0;
            bw.y = bad.1;
            bw.z = bad.2;
            assert!(bw.pack().is_err());
        }
        // Invalid perm rejected.
        assert!(Witness::unpack([0, 0, 1], &buf).is_err());
    }
}
