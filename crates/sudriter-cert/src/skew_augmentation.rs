//! Zero-trust verifier and wire codec for `SkewAugmentation` (SDT v2 opcode 40).
//!
//! Universal finite-field skew-augmentation lower bound (ASTRA MM333 §4,
//! Yang v3 §§3–4) over any binary tensor `T : A x B -> C` with an arbitrary
//! axis permutation `perm`:
//! - Auxiliary field `K = F_2[t] / (poly)` with `poly` monic, constant term 1,
//!   and irreducible over `F_2` of degree `1 <= deg <= MAX_DEG`.
//! - `k in {2, 3}` displacement maps: masks `L, P_1, ..., P_k, Z` in `A_K`
//!   with `F_2`-linearly independent `L` coordinates.
//! - Two matrices `Y, X : K^m -> B_K` (`k <= m <= b`) with `K`-rank `(Y) = m`,
//!   `T_L Y = T_{P_i} Y = 0`, and `T_L X = T_Z Y`.
//! - Exact binary injectivity (`free_word`): for every nonzero binary `x in B`,
//!   `T_L x, T_{P_1} x, ..., T_{P_k} x` are `K`-linearly independent.
//! - Exact `d = dim span T(A, B)` and `g = K_rank([T_Z Y | T_{P_i} X]) - K_rank(T_Z Y)`.
//! - Certifies `tensorRank_2(T) > cap` if no integers `(h, q, p)` satisfy:
//!   - `d + m + h <= cap`, `h >= 0`,
//!   - `k <= q <= min(h, k * m)`,
//!   - `g + p <= q + k * h`,
//!   - for `k == 2`: `0 <= p <= min(m, 2 * q)` and `2 * p >= q + min(2, m - p)`,
//!   - for `k == 3`: `2 * p >= 9 + q` (equivalently `p >= (9 + q).div_ceil(2)`).
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[40, perm: u8 (0..=5), payload_len: varint, payload...]`
//! where `payload` is:
//!   `deg: u8, poly: u32 LE, k: u8, a: u8, b: u8,`
//!   `masks: [[u16 LE; a]; k + 1], z_mask: [u16 LE; a],`
//!   `m: u8, y: [[u16 LE; b]; m], x: [[u16 LE; b]; m]`.
use crate::{
    TensorF2,
    output_transfer::{FastField, perm_index},
    rank,
    simultaneous_lifts::{is_irreducible_poly, slice_k},
};
use anyhow::{Context, Result, bail, ensure};

pub const MAX_BYTES: usize = 65_536;
pub const MAX_DEG: u8 = 16;
pub const MAX_A: usize = 12;
pub const MAX_B: usize = 14;
pub const MAX_C: usize = 32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub degree: u8,
    pub poly: u32,
    pub k: u8,
    pub masks: Vec<Vec<u16>>,
    pub z_mask: Vec<u16>,
    pub y: Vec<Vec<u16>>,
    pub x: Vec<Vec<u16>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Stats {
    pub d: usize,
    pub m: usize,
    pub k: usize,
    pub g: usize,
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    let _ = perm_index(perm)?;
    Ok(perm.map(usize::from))
}

fn check_elem_vec(v: &[u16], expected_len: usize, limit: u32, label: &str) -> Result<()> {
    ensure!(v.len() == expected_len, "skew augmentation {label} length");
    ensure!(
        v.iter().all(|&x| u32::from(x) < limit),
        "skew augmentation {label} element out of field"
    );
    Ok(())
}

/// Evaluate `T_mask(y) in K^c` for `y in K^b` using `FastField`.
pub fn apply_slice_ff(ff: &FastField, mat: &[Vec<u32>], y: &[u32]) -> Vec<u32> {
    let c = mat.first().map_or(0, Vec::len);
    let mut out = vec![0u32; c];
    for (&yj, row) in y.iter().zip(mat) {
        if yj != 0 {
            ff.mac_in_place(&mut out, yj, row);
        }
    }
    out
}

/// Verify binary injectivity over all nonzero binary `x in F_2^b` via Gray-code
/// scan: `[T_L x, T_{P_1} x, ..., T_{P_k} x]` must have exact `K`-rank `k + 1`.
pub fn check_free_word_k(ff: &FastField, mats: &[Vec<Vec<u32>>], b: usize, c: usize) -> bool {
    let k_len = mats.len();
    if (k_len != 3 && k_len != 4) || b == 0 || b > MAX_B || c < k_len || c > MAX_C {
        return false;
    }
    for mat in mats {
        if mat.len() != b || mat.iter().any(|row| row.len() != c) {
            return false;
        }
    }
    let mut cur = [[0u32; MAX_C]; 4];
    let mut buf = [[0u32; MAX_C]; 4];
    let mut pcols = [0usize; 4];
    let mut prev = 0u32;
    let total = 1u32 << b;
    for step in 1..total {
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        for m in 0..k_len {
            let src = &mats[m][bit];
            let dst = &mut cur[m][..c];
            for (d, &s) in dst.iter_mut().zip(src) {
                *d ^= s;
            }
            buf[m][..c].copy_from_slice(dst);
        }
        for r in 0..k_len {
            for (pr, &pc) in pcols[..r].iter().enumerate() {
                let coeff = buf[r][pc];
                if coeff != 0 {
                    if coeff == 1 {
                        for o in pc..c {
                            buf[r][o] ^= buf[pr][o];
                        }
                    } else {
                        for o in pc..c {
                            let s = buf[pr][o];
                            if s != 0 {
                                buf[r][o] ^= ff.mul(coeff, s);
                            }
                        }
                    }
                }
            }
            let Some(pc) = buf[r][..c].iter().position(|&v| v != 0) else {
                return false;
            };
            if r + 1 < k_len {
                let Some(inv) = ff.inv(buf[r][pc]) else {
                    return false;
                };
                if inv != 1 {
                    for o in pc..c {
                        let v = buf[r][o];
                        if v != 0 {
                            buf[r][o] = ff.mul(inv, v);
                        }
                    }
                }
            }
            pcols[r] = pc;
        }
    }
    true
}

/// Check whether integers `(h, q, p)` satisfy the skew-augmentation inequalities
/// for a given `h`. Returns `true` iff at least one feasible `(q, p)` exists.
fn feasible_at_h(m: usize, k: usize, g: usize, h: usize) -> Result<bool> {
    let km = k.checked_mul(m).context("skew augmentation k*m overflow")?;
    let q_hi = h.min(km);
    if q_hi < k {
        return Ok(false);
    }
    let kh = k.checked_mul(h).context("skew augmentation k*h overflow")?;
    for q in k..=q_hi {
        let bound = q.checked_add(kh).context("skew augmentation bound overflow")?;
        if k == 2 {
            let two_q = 2usize.checked_mul(q).context("skew augmentation 2*q overflow")?;
            let p_hi = m.min(two_q);
            for p in 0..=p_hi {
                let two_p = 2usize.checked_mul(p).context("skew augmentation 2*p overflow")?;
                let rhs = q
                    .checked_add(2usize.min(m - p))
                    .context("skew augmentation rhs overflow")?;
                if two_p < rhs {
                    continue;
                }
                let lhs = g.checked_add(p).context("skew augmentation lhs overflow")?;
                if lhs <= bound {
                    return Ok(true);
                }
            }
        } else if k == 3 {
            let p_lo = 9usize
                .checked_add(q)
                .context("skew augmentation 9+q overflow")?
                .div_ceil(2);
            let lhs = g.checked_add(p_lo).context("skew augmentation lhs overflow")?;
            if lhs <= bound {
                return Ok(true);
            }
        } else {
            bail!("skew augmentation unsupported k={k}");
        }
    }
    Ok(false)
}

/// Minimum certified lower bound `d + m + min feasible h` from exact invariants.
pub fn lower_bound_from_stats(d: usize, m: usize, k: usize, g: usize) -> Result<usize> {
    ensure!(k == 2 || k == 3, "skew augmentation unsupported k={k}");
    ensure!(m >= k, "skew augmentation requires m >= k");
    let base = d.checked_add(m).context("skew augmentation rank overflow")?;
    let h_limit = g
        .checked_add(m)
        .and_then(|v| v.checked_add(6))
        .context("skew augmentation h limit overflow")?;
    for h in 0..=h_limit {
        if feasible_at_h(m, k, g, h)? {
            return base.checked_add(h).context("skew augmentation lb overflow");
        }
    }
    bail!("skew augmentation no feasible h within limit")
}

/// Verify that no integers `(h, q, p)` with `h >= 0` and `d + m + h <= cap`
/// satisfy the skew-augmentation inequalities.
pub fn check_contradiction(d: usize, m: usize, k: usize, g: usize, cap: usize) -> Result<()> {
    ensure!(k == 2 || k == 3, "skew augmentation unsupported k={k}");
    ensure!(m >= k, "skew augmentation requires m >= k");
    let base = d.checked_add(m).context("skew augmentation rank overflow")?;
    if cap < base {
        return Ok(());
    }
    let h_max = cap - base;
    for h in 0..=h_max {
        if feasible_at_h(m, k, g, h)? {
            bail!(
                "skew augmentation feasible at h={h} (d={d}, m={m}, k={k}, g={g}, cap={cap})"
            );
        }
    }
    Ok(())
}

/// Recompute every mathematical premise from scratch over `T` and `w`.
pub fn compute_stats(t: &TensorF2, w: &Witness) -> Result<Stats> {
    t.validate()?;
    let perm = check_perm(w.perm)?;
    let r = t.permute(perm);
    let [a, b, c] = r.dims;
    let k = usize::from(w.k);
    ensure!(k == 2 || k == 3, "skew augmentation k must be 2 or 3");
    ensure!(
        (1..=MAX_A).contains(&a) && (k..=MAX_B).contains(&b) && (k + 1..=MAX_C).contains(&c),
        "skew augmentation shape out of bounds"
    );
    ensure!(
        (1..=MAX_DEG).contains(&w.degree),
        "skew augmentation degree out of bounds"
    );
    ensure!(
        a <= usize::from(w.degree),
        "skew augmentation requires a <= degree"
    );
    let ff = FastField::new(w.degree, w.poly)?;
    let limit = ff.limit();

    ensure!(
        w.masks.len() == k + 1,
        "skew augmentation mask count mismatch"
    );
    for mask in &w.masks {
        check_elem_vec(mask, a, limit, "mask")?;
    }
    check_elem_vec(&w.z_mask, a, limit, "Z mask")?;

    let m = w.y.len();
    ensure!(
        (k..=b).contains(&m) && w.x.len() == m,
        "skew augmentation Y/X row count out of bounds"
    );
    for row in &w.y {
        check_elem_vec(row, b, limit, "Y row")?;
    }
    for row in &w.x {
        check_elem_vec(row, b, limit, "X row")?;
    }

    let masks_u32: Vec<Vec<u32>> = w
        .masks
        .iter()
        .map(|row| row.iter().map(|&v| u32::from(v)).collect())
        .collect();
    let z_u32: Vec<u32> = w.z_mask.iter().map(|&v| u32::from(v)).collect();
    let y_u32: Vec<Vec<u32>> = w
        .y
        .iter()
        .map(|row| row.iter().map(|&v| u32::from(v)).collect())
        .collect();
    let x_u32: Vec<Vec<u32>> = w
        .x
        .iter()
        .map(|row| row.iter().map(|&v| u32::from(v)).collect())
        .collect();

    // L must have F_2-linearly independent coordinates.
    ensure!(
        rank(masks_u32[0].iter().copied()) == a,
        "skew augmentation L coordinates not F2-independent"
    );
    // Y must have exact K-rank m.
    ensure!(
        ff.rank(&y_u32, b) == m,
        "skew augmentation Y rows not K-independent"
    );

    let ms: Vec<Vec<Vec<u32>>> = masks_u32.iter().map(|mask| slice_k(&r, mask)).collect();
    for (mi, n_mat) in ms.iter().enumerate() {
        for y in &y_u32 {
            ensure!(
                apply_slice_ff(&ff, n_mat, y).iter().all(|&v| v == 0),
                "skew augmentation T_mask[{mi}] does not vanish on Y"
            );
        }
    }

    ensure!(
        check_free_word_k(&ff, &ms, b, c),
        "skew augmentation free_word injectivity check failed"
    );

    let m_z = slice_k(&r, &z_u32);
    let mut v_rows = Vec::with_capacity(m);
    for (yi, y) in y_u32.iter().enumerate() {
        let zy = apply_slice_ff(&ff, &m_z, y);
        let lx = apply_slice_ff(&ff, &ms[0], &x_u32[yi]);
        ensure!(lx == zy, "skew augmentation T_L X != T_Z Y");
        v_rows.push(zy);
    }

    let rk_v = ff.rank(&v_rows, c);
    let mut all_rows = Vec::with_capacity((k + 1) * m);
    all_rows.extend(v_rows);
    for n_mat in &ms[1..] {
        for x in &x_u32 {
            all_rows.push(apply_slice_ff(&ff, n_mat, x));
        }
    }
    let rk_all = ff.rank(&all_rows, c);
    let g = rk_all
        .checked_sub(rk_v)
        .context("skew augmentation negative g")?;
    let d = r.support(2).len();
    Ok(Stats { d, m, k, g })
}

pub fn verify(t: &TensorF2, cap: usize, w: &Witness) -> Result<()> {
    let stats = compute_stats(t, w)?;
    check_contradiction(stats.d, stats.m, stats.k, stats.g, cap)
}

impl Witness {
    pub fn pack(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        ensure!(
            is_irreducible_poly(self.degree, self.poly),
            "skew augmentation invalid irreducible polynomial"
        );
        let k = usize::from(self.k);
        ensure!(k == 2 || k == 3, "skew augmentation k must be 2 or 3");
        ensure!(
            self.masks.len() == k + 1,
            "skew augmentation mask count mismatch"
        );
        let a = self.masks[0].len();
        ensure!((1..=MAX_A).contains(&a), "skew augmentation a out of bounds");
        let limit = 1u32 << self.degree;
        for mask in &self.masks {
            check_elem_vec(mask, a, limit, "mask")?;
        }
        check_elem_vec(&self.z_mask, a, limit, "Z mask")?;
        let m = self.y.len();
        ensure!(m >= k && self.x.len() == m, "skew augmentation Y/X count");
        let b = self.y[0].len();
        ensure!(
            (k..=MAX_B).contains(&b) && m <= b,
            "skew augmentation b/m out of bounds"
        );
        for row in &self.y {
            check_elem_vec(row, b, limit, "Y row")?;
        }
        for row in &self.x {
            check_elem_vec(row, b, limit, "X row")?;
        }

        let n_elems = (k + 2)
            .checked_mul(a)
            .and_then(|v| {
                m.checked_mul(b)
                    .and_then(|mb| mb.checked_mul(2))
                    .and_then(|two_mb| v.checked_add(two_mb))
            })
            .context("skew augmentation element count overflow")?;
        let total = 9usize
            .checked_add(
                n_elems
                    .checked_mul(2)
                    .context("skew augmentation byte size overflow")?,
            )
            .context("skew augmentation byte size overflow")?;
        ensure!(total <= MAX_BYTES, "skew augmentation payload exceeds limit");

        let mut out = Vec::with_capacity(total);
        out.push(self.degree);
        out.extend_from_slice(&self.poly.to_le_bytes());
        out.push(self.k);
        out.push(a as u8);
        out.push(b as u8);
        for mask in &self.masks {
            for &v in mask {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        for &v in &self.z_mask {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.push(m as u8);
        for row in &self.y {
            for &v in row {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        for row in &self.x {
            for &v in row {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        debug_assert_eq!(out.len(), total);
        Ok(out)
    }

    pub fn unpack(perm: [u8; 3], mut buf: &[u8]) -> Result<Box<Self>> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
            let (head, tail) = b
                .split_at_checked(n)
                .context("truncated skew augmentation payload")?;
            *b = tail;
            Ok(head)
        }
        fn read_u16_vec(b: &mut &[u8], len: usize, limit: u32, label: &str) -> Result<Vec<u16>> {
            let raw = take(
                b,
                len.checked_mul(2)
                    .context("skew augmentation slice length overflow")?,
            )?;
            let mut out = Vec::with_capacity(len);
            for chunk in raw.chunks_exact(2) {
                let v = u16::from_le_bytes([chunk[0], chunk[1]]);
                ensure!(
                    u32::from(v) < limit,
                    "skew augmentation {label} element out of field"
                );
                out.push(v);
            }
            Ok(out)
        }

        let _ = check_perm(perm)?;
        ensure!(
            buf.len() <= MAX_BYTES,
            "oversized skew augmentation payload"
        );
        let degree = take(&mut buf, 1)?[0];
        let poly = u32::from_le_bytes(take(&mut buf, 4)?.try_into().unwrap());
        ensure!(
            is_irreducible_poly(degree, poly),
            "skew augmentation invalid irreducible polynomial"
        );
        let limit = 1u32 << degree;
        let k_u8 = take(&mut buf, 1)?[0];
        let k = usize::from(k_u8);
        ensure!(k == 2 || k == 3, "skew augmentation k must be 2 or 3");
        let a = usize::from(take(&mut buf, 1)?[0]);
        let b = usize::from(take(&mut buf, 1)?[0]);
        ensure!(
            (1..=MAX_A).contains(&a) && (k..=MAX_B).contains(&b),
            "skew augmentation a/b out of bounds"
        );
        let mut masks = Vec::with_capacity(k + 1);
        for _ in 0..=k {
            masks.push(read_u16_vec(&mut buf, a, limit, "mask")?);
        }
        let z_mask = read_u16_vec(&mut buf, a, limit, "Z mask")?;
        let m = usize::from(take(&mut buf, 1)?[0]);
        ensure!(
            (k..=b).contains(&m),
            "skew augmentation m out of bounds"
        );
        let mut y = Vec::with_capacity(m);
        for _ in 0..m {
            y.push(read_u16_vec(&mut buf, b, limit, "Y row")?);
        }
        let mut x = Vec::with_capacity(m);
        for _ in 0..m {
            x.push(read_u16_vec(&mut buf, b, limit, "X row")?);
        }
        ensure!(buf.is_empty(), "trailing skew augmentation payload bytes");
        Ok(Box::new(Self {
            perm,
            degree,
            poly,
            k: k_u8,
            masks,
            z_mask,
            y,
            x,
        }))
    }
}
