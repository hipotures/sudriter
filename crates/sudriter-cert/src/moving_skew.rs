//! Zero-trust verifier and wire codec for `MovingSkew` (SDT v2 opcode 41).
//!
//! Universal moving-annihilator skew and projective-equivalence tangent lower
//! bound over `K = F_2(t)` (ASTRA Frontier §2) for any binary tensor
//! `T : A x B -> C` with an arbitrary axis permutation `perm`:
//! - Polynomial lists `a_1, ..., a_n` in `A[t]` (`deg < len_a`) and
//!   `b_1, ..., b_m` in `B[t]` (`deg < len_b`), with `2 <= n, m <= 16` and
//!   `2 <= len_a, len_b <= 9`, each `K`-linearly independent (certified by full
//!   `F_2` rank at `t = 0`, at `t = 1`, or in the common top-degree block).
//! - Identical vanishing `T(a_i(t), b_j(t)) = 0` at every degree of `F_2[t]`.
//! - Binary freeness on at least one side: for every nonzero binary `y in B`,
//!   the vectors `T(a_i(t), y)` are `K`-independent (certified by full `F_2`
//!   rank at `t = 0`, at `t = 1`, or in the common top-degree block), OR the
//!   transposed condition holds for every nonzero binary `x in A`.
//! - `d = dim span_{F_2} T(A, B)`, tangent array `D_{ij}(t) = T(dot a_i, b_j)`
//!   (characteristic-2 formal derivative), `D = rank_{F_2} {D_{ij}(0)}`, and
//!   column/row ranks `l`, `l'` over all `(i, power)` / `(j, power)` entries.
//! - Both-side integer skew feasibility filter `(n, m, l)` and `(m, n, l')`.
//! - Moving projective-equivalence jump when `n == m >= 4`,
//!   `delta = m^2 - D < m - 3`, and every surviving tuple on both sides has
//!   `rho < m`: certifies `tensorRank_2(T) >= d + m*(m+1)/2 - delta`.
//!
//! Wire layout in SDT v2 (`codec.rs`):
//!   `[41, perm: u8 (0..=5), payload_len: varint, payload...]`
//! where `payload` is:
//!   `n: u8, m: u8, len_a: u8, len_b: u8,`
//!   `a_polys: [[u16 LE; len_a]; n], b_polys: [[u16 LE; len_b]; m]`.
use crate::{TensorF2, ones, output_transfer::perm_index, rank};
use anyhow::{Context, Result, bail, ensure};

pub const MAX_BYTES: usize = 65_536;
pub const MAX_A: usize = 16;
pub const MAX_B: usize = 16;
pub const MAX_C: usize = 32;
pub const MIN_LIST: usize = 2;
pub const MAX_LIST: usize = 16;
pub const MIN_POLY_LEN: usize = 2;
pub const MAX_POLY_LEN: usize = 9;
const MAX_TAN_LEN: usize = MAX_POLY_LEN + MAX_POLY_LEN - 2;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub perm: [u8; 3],
    pub a_polys: Vec<Vec<u16>>,
    pub b_polys: Vec<Vec<u16>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Stats {
    pub n: usize,
    pub m: usize,
    pub d: usize,
    pub d_tan: usize,
    pub l: usize,
    pub l_prime: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reason {
    SkewLeft,
    SkewRight,
    Moving,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SideSummary {
    any_survives: bool,
    all_rho_lt_m: bool,
}

fn check_perm(perm: [u8; 3]) -> Result<[usize; 3]> {
    let _ = perm_index(perm)?;
    Ok(perm.map(usize::from))
}

fn validate_poly_list(polys: &[Vec<u16>], axis_dim: Option<usize>, label: &str) -> Result<usize> {
    let n = polys.len();
    ensure!(
        (MIN_LIST..=MAX_LIST).contains(&n),
        "moving skew {label} list length {n} out of range {MIN_LIST}..={MAX_LIST}"
    );
    let plen = polys[0].len();
    ensure!(
        (MIN_POLY_LEN..=MAX_POLY_LEN).contains(&plen),
        "moving skew {label} polynomial length {plen} out of range {MIN_POLY_LEN}..={MAX_POLY_LEN}"
    );
    let limit = axis_dim.map_or(1u32 << 16, |dim| 1u32 << dim);
    for poly in polys {
        ensure!(
            poly.len() == plen,
            "moving skew {label} polynomial length mismatch"
        );
        ensure!(
            poly.iter().all(|&v| u32::from(v) < limit),
            "moving skew {label} coefficient out of axis range"
        );
    }
    Ok(plen)
}

/// Certify `K`-linear independence of polynomial vectors `polys` in `F_2[t]^a`
/// by checking full `F_2` rank at `t = 0`, in the common top-degree block, or
/// at `t = 1`.
fn is_k_independent(polys: &[Vec<u16>]) -> bool {
    let n = polys.len();
    let plen = polys[0].len();
    if rank(polys.iter().map(|p| u32::from(p[0]))) == n {
        return true;
    }
    if rank(polys.iter().map(|p| u32::from(p[plen - 1]))) == n {
        return true;
    }
    rank(
        polys
            .iter()
            .map(|p| p.iter().fold(0u32, |acc, &x| acc ^ u32::from(x))),
    ) == n
}

#[inline]
fn full_rank_u32(vecs: &[u32]) -> bool {
    let mut piv = [0u32; 32];
    for &(mut x) in vecs {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if piv[i] == 0 {
                piv[i] = x;
                break;
            }
            x ^= piv[i];
        }
        if x == 0 {
            return false;
        }
    }
    true
}

/// Compute `T(u, e_j)` for every `j in 0..b`.
#[inline]
fn contract_left_row(bits: &[u32], b: usize, u: u16, out: &mut [u32]) {
    out.fill(0);
    for i in ones(u32::from(u)) {
        let src = &bits[i * b..(i + 1) * b];
        for (dst, &s) in out.iter_mut().zip(src) {
            *dst ^= s;
        }
    }
}

#[inline]
fn apply_row(row: &[u32], v: u16) -> u32 {
    let mut acc = 0u32;
    for j in ones(u32::from(v)) {
        acc ^= row[j];
    }
    acc
}

/// Verify binary freeness on one oriented side: for every nonzero binary
/// `y in F_2^b`, at least one of the three specializations (`t = 0`, common
/// top-degree block, `t = 1`) yields `n` `F_2`-independent vectors `T(a_i, y)`.
fn free_side(bits: &[u32], b: usize, c: usize, polys: &[Vec<u16>]) -> bool {
    let n = polys.len();
    if n > c || b == 0 || b > MAX_B {
        return false;
    }
    let plen = polys[0].len();
    let mut t0 = vec![[0u32; MAX_LIST]; b];
    let mut tl = vec![[0u32; MAX_LIST]; b];
    let mut t1 = vec![[0u32; MAX_LIST]; b];
    let mut row = vec![0u32; b];
    for (i, p) in polys.iter().enumerate() {
        let u0 = p[0];
        let ul = p[plen - 1];
        let u1 = p.iter().fold(0u16, |acc, &x| acc ^ x);
        for (u, tbl) in [(u0, &mut t0), (ul, &mut tl), (u1, &mut t1)] {
            contract_left_row(bits, b, u, &mut row);
            for (j, &val) in row.iter().enumerate() {
                tbl[j][i] = val;
            }
        }
    }
    let mut cur0 = [0u32; MAX_LIST];
    let mut curl = [0u32; MAX_LIST];
    let mut cur1 = [0u32; MAX_LIST];
    let mut prev = 0u32;
    let total = 1u32 << b;
    for step in 1..total {
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        let s0 = &t0[bit][..n];
        let sl = &tl[bit][..n];
        let s1 = &t1[bit][..n];
        for i in 0..n {
            cur0[i] ^= s0[i];
            curl[i] ^= sl[i];
            cur1[i] ^= s1[i];
        }
        if !full_rank_u32(&cur0[..n])
            && !full_rank_u32(&curl[..n])
            && !full_rank_u32(&cur1[..n])
        {
            return false;
        }
    }
    true
}

/// Exact `F_2` rank of a small list of bit-packed rows (each word holds `c <= 32` bits).
fn f2_rank_packed(rows: &mut [Vec<u32>], nwords: usize, c: usize) -> usize {
    let mut r = 0usize;
    let nrows = rows.len();
    for word in 0..nwords {
        for bit in 0..c {
            let mask = 1u32 << bit;
            let Some(rel) = rows[r..].iter().position(|row| (row[word] & mask) != 0) else {
                continue;
            };
            rows.swap(r, r + rel);
            let (head, tail) = rows.split_at_mut(r + 1);
            let pivot = &head[r];
            for other in tail {
                if (other[word] & mask) != 0 {
                    for (dst, &src) in other[word..nwords].iter_mut().zip(&pivot[word..nwords]) {
                        *dst ^= src;
                    }
                }
            }
            r += 1;
            if r == nrows {
                return r;
            }
        }
    }
    r
}

fn side_feasibility(
    n: usize,
    m: usize,
    d: usize,
    d_tan: usize,
    cap: usize,
    col_rank: usize,
) -> Result<SideSummary> {
    ensure!(
        (MIN_LIST..=MAX_LIST).contains(&n) && (MIN_LIST..=MAX_LIST).contains(&m),
        "moving skew dimensions out of range"
    );
    let base = d.checked_add(m).context("moving skew d+m overflow")?;
    if cap < base {
        return Ok(SideSummary {
            any_survives: false,
            all_rho_lt_m: true,
        });
    }
    let k = n - 1;
    let h = cap - base;
    let g = d_tan.saturating_sub(col_rank);
    let km = k.checked_mul(m).context("moving skew k*m overflow")?;
    let q_hi = km.min(h);
    let kh = k.checked_mul(h).context("moving skew k*h overflow")?;
    let p_k_cap = k
        .checked_mul(k - 1)
        .context("moving skew k*(k-1) overflow")?
        / 2;
    let p_cap2 = p_k_cap
        .checked_mul(m)
        .context("moving skew C(k,2)*m overflow")?;
    let rho_lo = k.min(m);

    let mut any_survives = false;
    let mut all_rho_lt_m = true;
    for q in k..=q_hi {
        let bound = q.checked_add(kh).context("moving skew q+k*h overflow")?;
        if bound < g {
            continue;
        }
        let p_cap1 = k.checked_mul(q).context("moving skew k*q overflow")?;
        let p_hi_base = p_cap1.min(p_cap2).min(bound - g);
        let rho_hi = m.min(q);
        for rho in rho_lo..=rho_hi {
            let p_lo = if k >= 2 {
                let t1 = (k - 1)
                    .checked_mul(rho)
                    .context("moving skew (k-1)*rho overflow")?;
                let t2 = (k - 2)
                    .checked_mul(q - rho)
                    .context("moving skew (k-2)*(q-rho) overflow")?
                    .div_ceil(2);
                t1.checked_add(t2).context("moving skew p_lo overflow")?
            } else {
                0
            };
            let survives = if k == 2 {
                let two_q = 2usize.checked_mul(q).context("moving skew 2*q overflow")?;
                let p_hi = p_hi_base.min(m).min(two_q);
                let mut hit = false;
                for p in p_lo..=p_hi {
                    let two_p = 2usize.checked_mul(p).context("moving skew 2*p overflow")?;
                    let rhs = q
                        .checked_add(2usize.min(m - p))
                        .context("moving skew k=2 rhs overflow")?;
                    if two_p >= rhs {
                        hit = true;
                        break;
                    }
                }
                hit
            } else {
                p_lo <= p_hi_base
            };
            if survives {
                any_survives = true;
                if rho == m {
                    all_rho_lt_m = false;
                }
            }
        }
    }
    Ok(SideSummary {
        any_survives,
        all_rho_lt_m,
    })
}

/// Evaluate the finite skew feasibility filters and moving projective-equivalence
/// bound at `cap`. Returns `Some(reason)` iff `tensorRank_2(T) > cap` is proved.
pub fn decide(stats: &Stats, cap: usize) -> Result<Option<Reason>> {
    let left = side_feasibility(stats.n, stats.m, stats.d, stats.d_tan, cap, stats.l)?;
    if !left.any_survives {
        return Ok(Some(Reason::SkewLeft));
    }
    let right = side_feasibility(stats.m, stats.n, stats.d, stats.d_tan, cap, stats.l_prime)?;
    if !right.any_survives {
        return Ok(Some(Reason::SkewRight));
    }
    let n = stats.n;
    let m = stats.m;
    let n_sq = n.checked_mul(n).context("moving skew n*n overflow")?;
    if n == m && n >= 4 && stats.d_tan <= n_sq {
        let delta = n_sq - stats.d_tan;
        if delta.checked_add(3).context("moving skew delta overflow")? < n
            && left.all_rho_lt_m
            && right.all_rho_lt_m
        {
            let tri = n
                .checked_mul(n + 1)
                .context("moving skew n*(n+1) overflow")?
                / 2;
            let rhs = stats.d.checked_add(tri).context("moving skew rhs overflow")?;
            let lhs = cap.checked_add(delta).context("moving skew lhs overflow")?;
            if lhs < rhs {
                return Ok(Some(Reason::Moving));
            }
        }
    }
    Ok(None)
}

/// Minimum certified lower bound `lb` (first `OPEN` cap) from exact invariants.
pub fn lower_bound_from_stats(stats: &Stats) -> Result<usize> {
    let nm = stats
        .n
        .checked_mul(stats.m)
        .context("moving skew n*m overflow")?;
    let max_cap = stats
        .d
        .checked_add(stats.d_tan)
        .and_then(|v| v.checked_add(nm))
        .and_then(|v| v.checked_add(stats.n.max(stats.m).saturating_mul(2)))
        .and_then(|v| v.checked_add(32))
        .context("moving skew cap limit overflow")?;
    for cap in stats.d..=max_cap {
        if decide(stats, cap)?.is_none() {
            return Ok(cap);
        }
    }
    bail!("moving skew no open cap within limit")
}

/// Recompute every mathematical premise from scratch over `T` and `w`.
pub fn compute_stats(t: &TensorF2, w: &Witness) -> Result<Stats> {
    t.validate()?;
    let perm = check_perm(w.perm)?;
    let r = t.permute(perm);
    let [a, b, c] = r.dims;
    ensure!(
        (MIN_LIST..=MAX_A).contains(&a)
            && (MIN_LIST..=MAX_B).contains(&b)
            && (MIN_LIST..=MAX_C).contains(&c),
        "moving skew oriented shape {a}x{b}x{c} out of bounds"
    );
    let len_a = validate_poly_list(&w.a_polys, Some(a), "a")?;
    let len_b = validate_poly_list(&w.b_polys, Some(b), "b")?;
    let n = w.a_polys.len();
    let m = w.b_polys.len();
    ensure!(
        n <= a && m <= b && (n <= c || m <= c),
        "moving skew list lengths ({n}, {m}) incompatible with shape {a}x{b}x{c}"
    );
    ensure!(
        is_k_independent(&w.a_polys),
        "moving skew a_polys not K-independent"
    );
    ensure!(
        is_k_independent(&w.b_polys),
        "moving skew b_polys not K-independent"
    );

    // Precompute T(a_i[p], e_j) for fast convolution and tangent evaluation.
    let mut u_rows = vec![vec![0u32; b]; n * len_a];
    for (i, poly) in w.a_polys.iter().enumerate() {
        for (p, &coeff) in poly.iter().enumerate() {
            contract_left_row(&r.bits, b, coeff, &mut u_rows[i * len_a + p]);
        }
    }

    // Verify T(a_i(t), b_j(t)) == 0 identically at every power of t.
    let prod_len = len_a + len_b - 1;
    let mut conv = [0u32; MAX_POLY_LEN + MAX_POLY_LEN - 1];
    for i in 0..n {
        for (j, bp) in w.b_polys.iter().enumerate() {
            conv[..prod_len].fill(0);
            for p in 0..len_a {
                let row = &u_rows[i * len_a + p];
                for (q, &yq) in bp.iter().enumerate() {
                    conv[p + q] ^= apply_row(row, yq);
                }
            }
            ensure!(
                conv[..prod_len].iter().all(|&v| v == 0),
                "moving skew nonzero contraction at ({i}, {j})"
            );
        }
    }

    // Verify binary freeness on at least one side (check smaller side first).
    let free_ok = if b <= a {
        free_side(&r.bits, b, c, &w.a_polys) || {
            let rt = r.permute([1, 0, 2]);
            free_side(&rt.bits, a, c, &w.b_polys)
        }
    } else {
        let rt = r.permute([1, 0, 2]);
        free_side(&rt.bits, a, c, &w.b_polys) || free_side(&r.bits, b, c, &w.a_polys)
    };
    ensure!(free_ok, "moving skew binary freeness check failed");

    let d = r.support(2).len();

    // Tangent array D_{ij}(t) = T(dot a_i(t), b_j(t)), char-2 formal derivative.
    let tan_len = len_a + len_b - 2;
    debug_assert!(tan_len <= MAX_TAN_LEN);
    let mut d_piv = [0u32; 32];
    let mut d_tan = 0usize;
    let mut cols_j = vec![vec![0u32; n * tan_len]; m];
    let mut rows_i = vec![vec![0u32; m * tan_len]; n];
    let mut tbuf = [0u32; MAX_TAN_LEN];
    for i in 0..n {
        for (j, bp) in w.b_polys.iter().enumerate() {
            tbuf[..tan_len].fill(0);
            for p in (1..len_a).step_by(2) {
                let row = &u_rows[i * len_a + p];
                for (q, &yq) in bp.iter().enumerate() {
                    tbuf[p + q - 1] ^= apply_row(row, yq);
                }
            }
            if crate::insert(&mut d_piv, tbuf[0]) {
                d_tan += 1;
            }
            let cbase = i * tan_len;
            let rbase = j * tan_len;
            for (pw, &val) in tbuf[..tan_len].iter().enumerate() {
                cols_j[j][cbase + pw] = val;
                rows_i[i][rbase + pw] = val;
            }
        }
    }

    #[cfg(debug_assertions)]
    {
        // Sanity check char-2 identity T(dot a_i, b_j) == T(a_i, dot b_j).
        let mut alt = [0u32; MAX_TAN_LEN];
        for i in 0..n {
            for (j, bp) in w.b_polys.iter().enumerate() {
                alt[..tan_len].fill(0);
                for p in 0..len_a {
                    let row = &u_rows[i * len_a + p];
                    for q in (1..len_b).step_by(2) {
                        alt[p + q - 1] ^= apply_row(row, bp[q]);
                    }
                }
                let cbase = i * tan_len;
                for (pw, &val) in alt[..tan_len].iter().enumerate() {
                    debug_assert_eq!(cols_j[j][cbase + pw], val);
                }
            }
        }
    }

    let l = f2_rank_packed(&mut cols_j, n * tan_len, c);
    let l_prime = f2_rank_packed(&mut rows_i, m * tan_len, c);
    Ok(Stats {
        n,
        m,
        d,
        d_tan,
        l,
        l_prime,
    })
}

pub fn verify(t: &TensorF2, cap: usize, w: &Witness) -> Result<()> {
    let stats = compute_stats(t, w)?;
    match decide(&stats, cap)? {
        Some(_) => Ok(()),
        None => bail!(
            "moving skew open at cap={cap} (n={}, m={}, d={}, D={}, l={}, l'={})",
            stats.n,
            stats.m,
            stats.d,
            stats.d_tan,
            stats.l,
            stats.l_prime
        ),
    }
}

impl Witness {
    pub fn pack(&self) -> Result<Vec<u8>> {
        let _ = check_perm(self.perm)?;
        let len_a = validate_poly_list(&self.a_polys, None, "a")?;
        let len_b = validate_poly_list(&self.b_polys, None, "b")?;
        let n = self.a_polys.len();
        let m = self.b_polys.len();
        let n_elems = n
            .checked_mul(len_a)
            .and_then(|v| m.checked_mul(len_b).and_then(|w| v.checked_add(w)))
            .context("moving skew element count overflow")?;
        let total = 4usize
            .checked_add(
                n_elems
                    .checked_mul(2)
                    .context("moving skew byte size overflow")?,
            )
            .context("moving skew byte size overflow")?;
        ensure!(total <= MAX_BYTES, "moving skew payload exceeds limit");

        let mut out = Vec::with_capacity(total);
        out.push(n as u8);
        out.push(m as u8);
        out.push(len_a as u8);
        out.push(len_b as u8);
        for poly in &self.a_polys {
            for &v in poly {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        for poly in &self.b_polys {
            for &v in poly {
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
                .context("truncated moving skew payload")?;
            *b = tail;
            Ok(head)
        }
        fn read_polys(b: &mut &[u8], count: usize, plen: usize) -> Result<Vec<Vec<u16>>> {
            let nbytes = count
                .checked_mul(plen)
                .and_then(|v| v.checked_mul(2))
                .context("moving skew slice length overflow")?;
            let raw = take(b, nbytes)?;
            let mut out = Vec::with_capacity(count);
            for row in raw.chunks_exact(plen * 2) {
                let poly = row
                    .chunks_exact(2)
                    .map(|c| u16::from_le_bytes([c[0], c[1]]))
                    .collect();
                out.push(poly);
            }
            Ok(out)
        }

        let _ = check_perm(perm)?;
        ensure!(buf.len() <= MAX_BYTES, "oversized moving skew payload");
        let n = usize::from(take(&mut buf, 1)?[0]);
        let m = usize::from(take(&mut buf, 1)?[0]);
        let len_a = usize::from(take(&mut buf, 1)?[0]);
        let len_b = usize::from(take(&mut buf, 1)?[0]);
        ensure!(
            (MIN_LIST..=MAX_LIST).contains(&n) && (MIN_LIST..=MAX_LIST).contains(&m),
            "moving skew list count out of bounds"
        );
        ensure!(
            (MIN_POLY_LEN..=MAX_POLY_LEN).contains(&len_a)
                && (MIN_POLY_LEN..=MAX_POLY_LEN).contains(&len_b),
            "moving skew polynomial length out of bounds"
        );
        let a_polys = read_polys(&mut buf, n, len_a)?;
        let b_polys = read_polys(&mut buf, m, len_b)?;
        ensure!(buf.is_empty(), "trailing moving skew payload bytes");
        Ok(Box::new(Self {
            perm,
            a_polys,
            b_polys,
        }))
    }
}
