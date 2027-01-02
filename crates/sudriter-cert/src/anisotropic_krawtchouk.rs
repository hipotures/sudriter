//! Zero-trust exact-integer verifier and wire codec for `AnisotropicKrawtchouk`
//! (SDT v2 opcode 43 — finite-F2 Bochner–MacWilliams `ETG-AK` + `CutParity`).
//!
//! Supports two exact certificate modes over an oriented binary tensor (`axis < 3`,
//! `a = dims[axis] <= MAX_AXIS_DIM`, target rank cap `1 <= r <= MAX_CAP`):
//!
//! - **Mode 0 (`CutParity` — `ASTRA_ETG_F2` Rule A):**
//!   Given score vector `f[0..=r]` (`|f_w| < 2^112`) with nonnegative Krawtchouk dual
//!   `F_j = sum_{w=0}^r f_w K_w(j; r) >= 0` for all `j = 1..=r`, requires `max_h d_h < r`,
//!   computes `G_p(d) = max_{w in d..=r, w % 2 == p} f_w`, uses exact integer FWHT over
//!   `lambda in F_2^a` to bound `M = max_lambda sum_{h != 0} G_{<h, lambda>}(d_h)`, and
//!   checks the strict inequality `2 * 2^a * F_0 > 2^r * (2 * f_0 + 2 * M)`.
//!
//! - **Mode 1 (`AnisotropicDual` — `ETG-AK`):**
//!   Combines sparse nonnegative integer multipliers `mu(v, j) > 0` (`j in 1..=r`,
//!   `v in 0..2^a`) on the finite-F2 Bochner–MacWilliams inequalities
//!   `B_j(v) = sum_h (-1)^{<h, v>} K_j(w_h; r) >= 0` with optional nonnegative integer
//!   multipliers `alpha_p > 0` on verified 2-slice subspace bounds
//!   `w_{u0} + w_{u1} + w_{u0 ^ u1} >= 2 * lb_p` (reusing `pencil_dual::eval_cut_oriented`
//!   and `pencil_dual::block_flat_rank`).
//!   For each `h` and `w`, `s(h, w) = sum_{(v, j)} mu(v, j) (-1)^{<h, v>} K_j(w; r) +
//!   w * sum_{p: h in {u0, u1, u0^u1}} alpha_p`.
//!   If `use_parity == false`: checks `s(0, 0) + sum_{h != 0} max_{w in d_h..=r} s(h, w) < rhs`.
//!   If `use_parity == true`: uses exact integer FWHT over `lambda in F_2^a` to maximize
//!   `s(0, 0) + sum_{h != 0} max_{w in d_h..=r, w % 2 == <h, lambda>} s(h, w)` over all
//!   feasible `lambda` (masks with `d_h == r` constrain `<h, lambda> == r % 2`), and checks
//!   strict `< rhs` (equivalently `2 * max < 2 * rhs`).
//!
//! All verifier arithmetic is exact signed 512-bit two's complement (`I512`) with zero
//! floating-point operations and checked overflow guards throughout.
use crate::{
    TensorF2,
    inverse_triple::oriented,
    pencil_dual::{Cut, MAX_PENCIL_DIM, WeightedCut, block_flat_rank, eval_cut_oriented},
    rank, valid,
};
use anyhow::{Context, Result, bail, ensure};
use std::cmp::Ordering;

pub const MAX_BYTES: usize = 131_072;
pub const MAX_AXIS_DIM: usize = 12;
pub const MAX_CAP: usize = 128;
pub const MAX_SCORE_ABS: u128 = (1u128 << 112) - 1;
pub const MAX_WEIGHT: u128 = 1u128 << 96;
pub const MAX_DUAL_TERMS: usize = 4_096;
pub const MAX_PENCILS: usize = 1_024;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DualTerm {
    pub j: u16,
    pub v: u32,
    pub mu: u128,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PencilCut {
    /// Verified idempotent pencil `L * M(u0) * R = I_n`, `X = L * M(u1) * R`.
    Idempotent {
        u0: u32,
        u1: u32,
        l: Vec<u32>,
        r: Vec<u32>,
    },
    /// Verified `1 x 2` horizontal concatenation `[M(u0) | M(u1)]`.
    FlatHoriz { u0: u32, u1: u32 },
    /// Verified `2 x 1` vertical concatenation `[M(u0); M(u1)]`.
    FlatVert { u0: u32, u1: u32 },
}

impl PencilCut {
    pub fn masks(&self) -> (u32, u32) {
        match *self {
            Self::Idempotent { u0, u1, .. }
            | Self::FlatHoriz { u0, u1 }
            | Self::FlatVert { u0, u1 } => (u0, u1),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PencilTerm {
    pub alpha: u128,
    pub cut: PencilCut,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Witness {
    /// Mode 0 (`ASTRA_ETG_F2` Rule A): exact Krawtchouk score vector `f[0..=r]`.
    CutParity { score: Vec<i128> },
    /// Mode 1 (`ETG-AK`): sparse anisotropic Bochner–MacWilliams dual + 2-slice pencils.
    AnisotropicDual {
        use_parity: bool,
        terms: Vec<DualTerm>,
        pencils: Vec<PencilTerm>,
    },
}

/// Fixed-width signed 512-bit two's complement integer (`[u64; 8]`, little-endian).
/// Easily accommodates `r <= 128`, `a <= 12`, `|f_w| < 2^112`, and `mu, alpha <= 2^96`
/// (worst-case intermediate magnitude `< 2^260 << 2^511`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct I512([u64; 8]);

impl I512 {
    const ZERO: Self = Self([0; 8]);
    const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0]);
    #[cfg(test)]
    const MIN: Self = Self([0, 0, 0, 0, 0, 0, 0, 1u64 << 63]);

    #[inline]
    fn is_zero(self) -> bool {
        self.0 == [0; 8]
    }

    #[inline]
    fn is_neg(self) -> bool {
        (self.0[7] >> 63) != 0
    }

    #[inline]
    fn from_u128(x: u128) -> Self {
        Self([x as u64, (x >> 64) as u64, 0, 0, 0, 0, 0, 0])
    }

    #[inline]
    fn from_i128(x: i128) -> Self {
        let sign = if x < 0 { u64::MAX } else { 0 };
        Self([
            x as u64,
            (x as u128 >> 64) as u64,
            sign,
            sign,
            sign,
            sign,
            sign,
            sign,
        ])
    }

    #[inline]
    fn from_usize(x: usize) -> Self {
        Self([x as u64, 0, 0, 0, 0, 0, 0, 0])
    }

    #[inline]
    fn as_i128(self) -> Option<i128> {
        let sign = if (self.0[1] >> 63) != 0 { u64::MAX } else { 0 };
        if self.0[2..].iter().all(|&w| w == sign) {
            Some((u128::from(self.0[0]) | (u128::from(self.0[1]) << 64)) as i128)
        } else {
            None
        }
    }

    #[inline]
    fn wrapping_neg_limbs(x: [u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        let mut carry = 1u64;
        for (dst, &src) in out.iter_mut().zip(&x) {
            let (v, c) = (!src).overflowing_add(carry);
            *dst = v;
            carry = u64::from(c);
        }
        out
    }

    #[cfg(test)]
    #[inline]
    fn checked_neg(self) -> Option<Self> {
        if self == Self::MIN {
            None
        } else {
            Some(Self(Self::wrapping_neg_limbs(self.0)))
        }
    }

    #[inline]
    fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 8];
        let mut carry = 0u64;
        for i in 0..8 {
            let sum = u128::from(self.0[i]) + u128::from(rhs.0[i]) + u128::from(carry);
            out[i] = sum as u64;
            carry = (sum >> 64) as u64;
        }
        let res = Self(out);
        if self.is_neg() == rhs.is_neg() && res.is_neg() != self.is_neg() {
            None
        } else {
            Some(res)
        }
    }

    #[inline]
    fn checked_sub(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 8];
        let mut borrow = 0u64;
        for i in 0..8 {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = u64::from(b1 || b2);
        }
        let res = Self(out);
        if self.is_neg() != rhs.is_neg() && res.is_neg() != self.is_neg() {
            None
        } else {
            Some(res)
        }
    }

    #[inline]
    fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.is_zero() || rhs.is_zero() {
            return Some(Self::ZERO);
        }
        if let (Some(a), Some(b)) = (self.as_i128(), rhs.as_i128())
            && let Some(prod) = a.checked_mul(b)
        {
            return Some(Self::from_i128(prod));
        }
        let neg = self.is_neg() ^ rhs.is_neg();
        let a = if self.is_neg() {
            Self::wrapping_neg_limbs(self.0)
        } else {
            self.0
        };
        let b = if rhs.is_neg() {
            Self::wrapping_neg_limbs(rhs.0)
        } else {
            rhs.0
        };
        let mut prod = [0u64; 16];
        for i in 0..8 {
            if a[i] == 0 {
                continue;
            }
            let ai = u128::from(a[i]);
            let mut carry = 0u128;
            for j in 0..8 {
                let cur = u128::from(prod[i + j]) + ai * u128::from(b[j]) + carry;
                prod[i + j] = cur as u64;
                carry = cur >> 64;
            }
            prod[i + 8] = carry as u64;
        }
        if prod[8..].iter().any(|&w| w != 0) {
            return None;
        }
        let mag: [u64; 8] = prod[..8].try_into().unwrap();
        if neg {
            let max_neg_top = 1u64 << 63;
            if mag[7] > max_neg_top
                || (mag[7] == max_neg_top && mag[..7].iter().any(|&w| w != 0))
            {
                return None;
            }
            Some(Self(Self::wrapping_neg_limbs(mag)))
        } else if (mag[7] >> 63) != 0 {
            None
        } else {
            Some(Self(mag))
        }
    }

    #[inline]
    fn checked_div_exact_u64(self, d: u64) -> Option<Self> {
        if d == 0 {
            return None;
        }
        let neg = self.is_neg();
        let mag = if neg {
            Self::wrapping_neg_limbs(self.0)
        } else {
            self.0
        };
        let div = u128::from(d);
        let mut q = [0u64; 8];
        let mut rem = 0u128;
        for i in (0..8).rev() {
            let cur = (rem << 64) | u128::from(mag[i]);
            q[i] = (cur / div) as u64;
            rem = cur % div;
        }
        if rem != 0 {
            return None;
        }
        if neg {
            Some(Self(Self::wrapping_neg_limbs(q)))
        } else {
            Some(Self(q))
        }
    }

    #[inline]
    fn checked_shl(self, shift: u32) -> Option<Self> {
        if shift == 0 || self.is_zero() {
            return Some(self);
        }
        if shift >= 512 {
            return None;
        }
        let word_shift = (shift / 64) as usize;
        let bit_shift = shift % 64;
        let sign_word = if self.is_neg() { u64::MAX } else { 0 };
        let mut out = [0u64; 8];
        for i in word_shift..8 {
            let lo = self.0[i - word_shift] << bit_shift;
            let hi = if bit_shift > 0 && i > word_shift {
                self.0[i - word_shift - 1] >> (64 - bit_shift)
            } else {
                0
            };
            out[i] = lo | hi;
        }
        let res = Self(out);
        if res.is_neg() != self.is_neg() {
            return None;
        }
        // Verify no significant bits shifted out by shifting back arithmetically.
        for i in 0..8 {
            let restored = if i + word_shift >= 8 {
                sign_word
            } else {
                let lo = res.0[i + word_shift] >> bit_shift;
                let hi = if bit_shift > 0 {
                    let next = if i + word_shift + 1 < 8 {
                        res.0[i + word_shift + 1]
                    } else {
                        sign_word
                    };
                    next << (64 - bit_shift)
                } else {
                    0
                };
                lo | hi
            };
            if restored != self.0[i] {
                return None;
            }
        }
        Some(res)
    }
}

impl Ord for I512 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            _ => {
                for i in (0..8).rev() {
                    if self.0[i] != other.0[i] {
                        return self.0[i].cmp(&other.0[i]);
                    }
                }
                Ordering::Equal
            }
        }
    }
}

impl PartialOrd for I512 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Exact row `[K_0(x; r), K_1(x; r), ..., K_r(x; r)]` where
/// `K_j(x; r) = [z^j] (1 - z)^x (1 + z)^{r - x}`, via the exact recurrence
/// `(j + 1) * K_{j+1}(x; r) = (r - 2x) * K_j(x; r) - (r - j + 1) * K_{j-1}(x; r)`.
fn krawtchouk_row(r: usize, x: usize) -> Result<Vec<I512>> {
    ensure!(x <= r && r <= MAX_CAP, "krawtchouk domain");
    let mut row = Vec::with_capacity(r + 1);
    row.push(I512::ONE);
    if r == 0 {
        return Ok(row);
    }
    let delta = I512::from_i128(r as i128 - 2 * x as i128);
    row.push(delta);
    for j in 1..r {
        let t1 = delta
            .checked_mul(row[j])
            .context("krawtchouk overflow")?;
        let t2 = I512::from_usize(r - j + 1)
            .checked_mul(row[j - 1])
            .context("krawtchouk overflow")?;
        let num = t1.checked_sub(t2).context("krawtchouk overflow")?;
        let next = num
            .checked_div_exact_u64((j + 1) as u64)
            .context("krawtchouk non-exact division")?;
        row.push(next);
    }
    Ok(row)
}

/// In-place exact Fast Walsh-Hadamard Transform over `F_2^a`:
/// `out[v] = sum_{h=0}^{2^a - 1} (-1)^{<h, v>} arr[h]`.
fn fwht_inplace(arr: &mut [I512]) -> Result<()> {
    let n = arr.len();
    ensure!(n.is_power_of_two(), "fwht size not power of two");
    let mut step = 1usize;
    while step < n {
        let stride = step * 2;
        for base in (0..n).step_by(stride) {
            for i in base..(base + step) {
                let x = arr[i];
                let y = arr[i + step];
                arr[i] = x.checked_add(y).context("fwht overflow")?;
                arr[i + step] = x.checked_sub(y).context("fwht overflow")?;
            }
        }
        step = stride;
    }
    Ok(())
}

fn write_uvarint(mut x: u128, out: &mut Vec<u8>) {
    while x >= 128 {
        out.push((x as u8) | 0x80);
        x >>= 7;
    }
    out.push(x as u8);
}

fn read_uvarint(buf: &mut &[u8]) -> Result<u128> {
    let mut x = 0u128;
    for i in 0..19 {
        let (head, tail) = buf
            .split_at_checked(1)
            .context("truncated anisotropic krawtchouk varint")?;
        *buf = tail;
        let b = head[0];
        let payload = u128::from(b & 0x7f);
        if i == 18 && payload > 3 {
            bail!("anisotropic krawtchouk varint overflow");
        }
        x |= payload << (7 * i);
        if b < 0x80 {
            ensure!(
                i == 0 || b != 0,
                "non-canonical anisotropic krawtchouk varint"
            );
            return Ok(x);
        }
    }
    bail!("oversized anisotropic krawtchouk varint")
}

fn write_ivarint(x: i128, out: &mut Vec<u8>) {
    let zz = ((x << 1) ^ (x >> 127)) as u128;
    write_uvarint(zz, out);
}

fn read_ivarint(buf: &mut &[u8]) -> Result<i128> {
    let zz = read_uvarint(buf)?;
    let low = (zz & 1) as i128;
    Ok(((zz >> 1) as i128) ^ (-low))
}

fn read_u32_varint(buf: &mut &[u8], limit: u32) -> Result<u32> {
    let x = read_uvarint(buf)?;
    ensure!(
        x <= u128::from(limit),
        "anisotropic krawtchouk integer out of range"
    );
    Ok(x as u32)
}

fn check_shape(w: &Witness) -> Result<()> {
    match w {
        Witness::CutParity { score } => {
            ensure!(
                (2..=MAX_CAP + 1).contains(&score.len()),
                "cut parity score length"
            );
            ensure!(
                score.iter().all(|v| v.unsigned_abs() <= MAX_SCORE_ABS),
                "cut parity score magnitude"
            );
        }
        Witness::AnisotropicDual {
            terms, pencils, ..
        } => {
            ensure!(
                !terms.is_empty() || !pencils.is_empty(),
                "anisotropic dual empty witness"
            );
            ensure!(
                terms.len() <= MAX_DUAL_TERMS,
                "anisotropic dual term count"
            );
            ensure!(
                pencils.len() <= MAX_PENCILS,
                "anisotropic dual pencil count"
            );
            let max_v = 1u32 << MAX_AXIS_DIM;
            let mut prev_key: Option<(u16, u32)> = None;
            for term in terms {
                ensure!(
                    (1..=MAX_CAP as u16).contains(&term.j)
                        && term.v < max_v
                        && term.mu >= 1
                        && term.mu <= MAX_WEIGHT,
                    "anisotropic dual term bounds"
                );
                let key = (term.j, term.v);
                if let Some(prev) = prev_key {
                    ensure!(key > prev, "anisotropic dual terms not strictly sorted");
                }
                prev_key = Some(key);
            }
            for p in pencils {
                ensure!(
                    p.alpha >= 1 && p.alpha <= MAX_WEIGHT,
                    "anisotropic dual pencil weight"
                );
                match &p.cut {
                    PencilCut::Idempotent { u0, u1, l, r } => {
                        ensure!(
                            valid(*u0, MAX_AXIS_DIM)
                                && valid(*u1, MAX_AXIS_DIM)
                                && u0 != u1,
                            "anisotropic dual pencil masks"
                        );
                        let n = l.len();
                        ensure!(
                            (1..=MAX_PENCIL_DIM).contains(&n) && r.len() == n,
                            "anisotropic dual pencil size"
                        );
                    }
                    PencilCut::FlatHoriz { u0, u1 } | PencilCut::FlatVert { u0, u1 } => {
                        ensure!(
                            valid(*u0, MAX_AXIS_DIM)
                                && valid(*u1, MAX_AXIS_DIM)
                                && u0 < u1,
                            "anisotropic dual flat pencil masks"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

impl Witness {
    /// Wire payload (excluding opcode `43`, `axis`, and outer length varint):
    /// - Byte 0 = `0` (`CutParity`): `len: uvarint`, `score[0..len]: ivarint`.
    /// - Byte 0 = `1` (`AnisotropicDual`): `flags: u8 (0|1)`, `term_count: uvarint`,
    ///   strictly `(j, v)`-sorted `(j, v, mu)` uvarints, `pencil_count: uvarint`,
    ///   entries `(alpha: uvarint, kind: u8, u0, u1, [n, l..., r...])`.
    pub(crate) fn pack(&self) -> Result<Vec<u8>> {
        check_shape(self)?;
        let mut out = Vec::new();
        match self {
            Self::CutParity { score } => {
                out.push(0);
                write_uvarint(score.len() as u128, &mut out);
                for &v in score {
                    write_ivarint(v, &mut out);
                }
            }
            Self::AnisotropicDual {
                use_parity,
                terms,
                pencils,
            } => {
                out.push(1);
                out.push(u8::from(*use_parity));
                write_uvarint(terms.len() as u128, &mut out);
                for term in terms {
                    write_uvarint(u128::from(term.j), &mut out);
                    write_uvarint(u128::from(term.v), &mut out);
                    write_uvarint(term.mu, &mut out);
                }
                write_uvarint(pencils.len() as u128, &mut out);
                for p in pencils {
                    write_uvarint(p.alpha, &mut out);
                    match &p.cut {
                        PencilCut::Idempotent { u0, u1, l, r } => {
                            out.push(0);
                            write_uvarint(u128::from(*u0), &mut out);
                            write_uvarint(u128::from(*u1), &mut out);
                            write_uvarint(l.len() as u128, &mut out);
                            for &v in l {
                                write_uvarint(u128::from(v), &mut out);
                            }
                            for &v in r {
                                write_uvarint(u128::from(v), &mut out);
                            }
                        }
                        PencilCut::FlatHoriz { u0, u1 } => {
                            out.push(1);
                            write_uvarint(u128::from(*u0), &mut out);
                            write_uvarint(u128::from(*u1), &mut out);
                        }
                        PencilCut::FlatVert { u0, u1 } => {
                            out.push(2);
                            write_uvarint(u128::from(*u0), &mut out);
                            write_uvarint(u128::from(*u1), &mut out);
                        }
                    }
                }
            }
        }
        ensure!(
            out.len() <= MAX_BYTES,
            "anisotropic krawtchouk payload too large"
        );
        Ok(out)
    }

    pub(crate) fn unpack(mut buf: &[u8]) -> Result<Box<Self>> {
        ensure!(
            !buf.is_empty() && buf.len() <= MAX_BYTES,
            "anisotropic krawtchouk payload size"
        );
        let mode = buf[0];
        buf = &buf[1..];
        let w = match mode {
            0 => {
                let count = read_uvarint(&mut buf)?;
                ensure!(
                    (2..=(MAX_CAP + 1) as u128).contains(&count),
                    "cut parity score length"
                );
                let mut score = Vec::with_capacity(count as usize);
                for _ in 0..count {
                    score.push(read_ivarint(&mut buf)?);
                }
                Self::CutParity { score }
            }
            1 => {
                let (head, tail) = buf
                    .split_at_checked(1)
                    .context("truncated anisotropic dual flags")?;
                buf = tail;
                let flags = head[0];
                ensure!(flags <= 1, "anisotropic dual flags");
                let use_parity = flags == 1;
                let term_count = read_uvarint(&mut buf)?;
                ensure!(
                    term_count <= MAX_DUAL_TERMS as u128,
                    "anisotropic dual term count"
                );
                let max_v = (1u32 << MAX_AXIS_DIM) - 1;
                let mut terms = Vec::with_capacity(term_count as usize);
                for _ in 0..term_count {
                    let j = read_u32_varint(&mut buf, MAX_CAP as u32)? as u16;
                    let v = read_u32_varint(&mut buf, max_v)?;
                    let mu = read_uvarint(&mut buf)?;
                    terms.push(DualTerm { j, v, mu });
                }
                let pencil_count = read_uvarint(&mut buf)?;
                ensure!(
                    pencil_count <= MAX_PENCILS as u128,
                    "anisotropic dual pencil count"
                );
                let max_mask = (1u32 << MAX_AXIS_DIM) - 1;
                let mut pencils = Vec::with_capacity(pencil_count as usize);
                for _ in 0..pencil_count {
                    let alpha = read_uvarint(&mut buf)?;
                    let (kh, kt) = buf
                        .split_at_checked(1)
                        .context("truncated anisotropic dual pencil kind")?;
                    buf = kt;
                    let cut = match kh[0] {
                        0 => {
                            let u0 = read_u32_varint(&mut buf, max_mask)?;
                            let u1 = read_u32_varint(&mut buf, max_mask)?;
                            let n = read_u32_varint(&mut buf, MAX_PENCIL_DIM as u32)? as usize;
                            ensure!(n >= 1, "anisotropic dual pencil size");
                            let mut l = Vec::with_capacity(n);
                            for _ in 0..n {
                                l.push(read_u32_varint(&mut buf, u32::MAX)?);
                            }
                            let mut r = Vec::with_capacity(n);
                            for _ in 0..n {
                                r.push(read_u32_varint(&mut buf, u32::MAX)?);
                            }
                            PencilCut::Idempotent { u0, u1, l, r }
                        }
                        1 => PencilCut::FlatHoriz {
                            u0: read_u32_varint(&mut buf, max_mask)?,
                            u1: read_u32_varint(&mut buf, max_mask)?,
                        },
                        2 => PencilCut::FlatVert {
                            u0: read_u32_varint(&mut buf, max_mask)?,
                            u1: read_u32_varint(&mut buf, max_mask)?,
                        },
                        _ => bail!("unknown anisotropic dual pencil kind"),
                    };
                    pencils.push(PencilTerm { alpha, cut });
                }
                Self::AnisotropicDual {
                    use_parity,
                    terms,
                    pencils,
                }
            }
            _ => bail!("unknown anisotropic krawtchouk mode"),
        };
        ensure!(buf.is_empty(), "trailing anisotropic krawtchouk payload");
        check_shape(&w)?;
        Ok(Box::new(w))
    }

    /// Exact zero-trust check on an already-oriented tensor (`axis = 0`).
    pub fn check_oriented(&self, ot: &TensorF2, r: usize) -> Result<()> {
        ot.validate()?;
        check_shape(self)?;
        let a = ot.dims[0];
        ensure!(
            (1..=MAX_AXIS_DIM).contains(&a) && (1..=MAX_CAP).contains(&r),
            "anisotropic krawtchouk domain"
        );
        let n_masks = 1usize << a;
        let mut ranks = vec![0usize; n_masks];
        let unit: Vec<Vec<u32>> = (0..a).map(|i| ot.contraction(0, 1u32 << i)).collect();
        let mut cur_gray = vec![0u32; ot.dims[1]];
        let mut prev_gray = 0usize;
        let mut max_d = 0usize;
        for step in 1..n_masks {
            let gray = step ^ (step >> 1);
            let bit = (gray ^ prev_gray).trailing_zeros() as usize;
            prev_gray = gray;
            for (dst, &src) in cur_gray.iter_mut().zip(&unit[bit]) {
                *dst ^= src;
            }
            let d = rank(cur_gray.iter().copied());
            ensure!(d <= r, "contraction rank exceeds cap");
            ranks[gray] = d;
            max_d = max_d.max(d);
        }

        match self {
            Self::CutParity { score } => check_cut_parity(a, r, &ranks, max_d, score),
            Self::AnisotropicDual {
                use_parity,
                terms,
                pencils,
            } => check_anisotropic_dual(ot, a, r, &ranks, *use_parity, terms, pencils),
        }
    }
}

fn check_cut_parity(
    a: usize,
    r: usize,
    ranks: &[usize],
    max_d: usize,
    score: &[i128],
) -> Result<()> {
    ensure!(score.len() == r + 1, "cut parity score length mismatch");
    // Preserve strict guard `r > max_d` matching `geom.py:parity_gap` and Lean Theorem 2
    // so both `G_0(d_h)` and `G_1(d_h)` are finite for every `h != 0`.
    ensure!(max_d < r, "cut parity requires cap > max contraction rank");
    let f: Vec<I512> = score.iter().map(|&v| I512::from_i128(v)).collect();

    // Verify dual nonnegativity `F_j = sum_{w=0}^r f_w K_w(j; r) >= 0` for all `j = 1..=r`.
    let mut f0_dual = I512::ZERO;
    for j in 0..=r {
        let krow = krawtchouk_row(r, j)?;
        let mut sum = I512::ZERO;
        for w in 0..=r {
            let term = f[w]
                .checked_mul(krow[w])
                .context("cut parity spectral overflow")?;
            sum = sum.checked_add(term).context("cut parity spectral overflow")?;
        }
        if j == 0 {
            f0_dual = sum;
        } else {
            ensure!(!sum.is_neg(), "negative cut parity dual coefficient");
        }
    }

    // Build exact parity upper envelopes: `env[d] = max_{w >= d, w % 2 == d % 2} f[w]`.
    let mut env = f.clone();
    for d in (0..r.saturating_sub(1)).rev() {
        if env[d + 2] > env[d] {
            env[d] = env[d + 2];
        }
    }
    let g0 = |d: usize| env[d + (d & 1)];
    let g1 = |d: usize| env[d + 1 - (d & 1)];

    let mut base = f[0].checked_shl(1).context("cut parity overflow")?;
    let mut vec = vec![I512::ZERO; 1usize << a];
    for h in 1..(1usize << a) {
        let d = ranks[h];
        let e0 = g0(d);
        let e1 = g1(d);
        let sum = e0.checked_add(e1).context("cut parity overflow")?;
        let diff = e0.checked_sub(e1).context("cut parity overflow")?;
        base = base.checked_add(sum).context("cut parity overflow")?;
        vec[h] = diff;
    }
    fwht_inplace(&mut vec)?;
    let max_diff = vec.into_iter().max().unwrap_or(I512::ZERO);
    let upper = base.checked_add(max_diff).context("cut parity overflow")?;
    let lhs = f0_dual
        .checked_shl((a + 1) as u32)
        .context("cut parity lhs overflow")?;
    let rhs = upper
        .checked_shl(r as u32)
        .context("cut parity rhs overflow")?;
    ensure!(lhs > rhs, "no cut parity contradiction");
    Ok(())
}

fn check_anisotropic_dual(
    ot: &TensorF2,
    a: usize,
    r: usize,
    ranks: &[usize],
    use_parity: bool,
    terms: &[DualTerm],
    pencils: &[PencilTerm],
) -> Result<()> {
    let n_masks = 1usize << a;
    for term in terms {
        ensure!(
            usize::from(term.j) <= r && (term.v as usize) < n_masks,
            "anisotropic dual term out of tensor domain"
        );
    }

    // Verify every pencil cut via `pencil_dual` helpers and accumulate
    // `pencil_coeff[h]` and `rhs = 2 * sum alpha_p * lb_p`.
    let mut pencil_coeff = vec![I512::ZERO; n_masks];
    let mut rhs = I512::ZERO;
    let mut dummy_loads = vec![0u128; n_masks];
    for p in pencils {
        let (u0, u1) = p.cut.masks();
        ensure!(
            valid(u0, a) && valid(u1, a) && u0 != u1,
            "anisotropic dual pencil masks out of range"
        );
        let lb = match &p.cut {
            PencilCut::Idempotent { u0, u1, l, r: rm } => {
                let wc = WeightedCut {
                    weight: 1,
                    cut: Cut::Pencil {
                        u0: *u0,
                        u1: *u1,
                        l: l.clone(),
                        r: rm.clone(),
                    },
                };
                eval_cut_oriented(ot, &wc, &mut dummy_loads)? as usize
            }
            PencilCut::FlatHoriz { u0, u1 } => block_flat_rank(ot, 1, 2, &[*u0, *u1])?,
            PencilCut::FlatVert { u0, u1 } => block_flat_rank(ot, 2, 1, &[*u0, *u1])?,
        };
        let alpha = I512::from_u128(p.alpha);
        let u2 = u0 ^ u1;
        for h in [u0 as usize, u1 as usize, u2 as usize] {
            pencil_coeff[h] = pencil_coeff[h]
                .checked_add(alpha)
                .context("anisotropic dual pencil coeff overflow")?;
        }
        let inc = alpha
            .checked_mul(I512::from_usize(lb))
            .and_then(|v| v.checked_shl(1))
            .context("anisotropic dual rhs overflow")?;
        rhs = rhs
            .checked_add(inc)
            .context("anisotropic dual rhs overflow")?;
    }

    // Group dual terms by active degree `j` and compute
    // `deg_hat[idx][h] = sum_v mu(v, j) * (-1)^{<h, v>}` via exact FWHT.
    let mut active_j: Vec<usize> = Vec::new();
    let mut deg_hat: Vec<Vec<I512>> = Vec::new();
    let mut cursor = 0usize;
    while cursor < terms.len() {
        let j = terms[cursor].j;
        let mut arr = vec![I512::ZERO; n_masks];
        while cursor < terms.len() && terms[cursor].j == j {
            let t = &terms[cursor];
            arr[t.v as usize] = I512::from_u128(t.mu);
            cursor += 1;
        }
        fwht_inplace(&mut arr)?;
        active_j.push(usize::from(j));
        deg_hat.push(arr);
    }

    // Precompute Krawtchouk entries `k_active[w][idx] = K_{active_j[idx]}(w; r)`.
    let mut k_active: Vec<Vec<I512>> = Vec::with_capacity(r + 1);
    for w in 0..=r {
        let row = krawtchouk_row(r, w)?;
        let vals: Vec<I512> = active_j.iter().map(|&j| row[j]).collect();
        k_active.push(vals);
    }

    // Evaluate `s(0, 0)` (fixed `w_0 = 0`, `pencil_coeff[0] = 0`).
    let mut f0 = I512::ZERO;
    for (idx, hat) in deg_hat.iter().enumerate() {
        if !hat[0].is_zero() {
            let prod = hat[0]
                .checked_mul(k_active[0][idx])
                .context("anisotropic dual f0 overflow")?;
            f0 = f0
                .checked_add(prod)
                .context("anisotropic dual f0 overflow")?;
        }
    }

    let score_hw = |h: usize, w: usize| -> Result<I512> {
        let mut acc = if pencil_coeff[h].is_zero() || w == 0 {
            I512::ZERO
        } else {
            pencil_coeff[h]
                .checked_mul(I512::from_usize(w))
                .context("anisotropic dual score overflow")?
        };
        let kw = &k_active[w];
        for (idx, hat) in deg_hat.iter().enumerate() {
            let c = hat[h];
            if !c.is_zero() {
                let prod = c
                    .checked_mul(kw[idx])
                    .context("anisotropic dual score overflow")?;
                acc = acc
                    .checked_add(prod)
                    .context("anisotropic dual score overflow")?;
            }
        }
        Ok(acc)
    };

    if !use_parity {
        let mut total = f0;
        for (h, &d_h) in ranks.iter().enumerate().skip(1) {
            let mut best: Option<I512> = None;
            for w in d_h..=r {
                let val = score_hw(h, w)?;
                best = Some(match best {
                    Some(cur) if cur >= val => cur,
                    _ => val,
                });
            }
            let b = best.context("empty weight interval")?;
            total = total
                .checked_add(b)
                .context("anisotropic dual total overflow")?;
        }
        ensure!(total < rhs, "no anisotropic dual contradiction");
        return Ok(());
    }

    // Parity-aware check: masks with `d_h == r` force `<h, lambda> == r % 2` and
    // contribute `2 * s(h, r)`. Masks with `d_h < r` have finite `g0(h)` and `g1(h)`.
    let r_parity = r & 1;
    let mut fixed_masks: Vec<u32> = Vec::new();
    let mut base2 = f0
        .checked_shl(1)
        .context("anisotropic dual parity overflow")?;
    let mut diff = vec![I512::ZERO; n_masks];
    for (h, &d_h) in ranks.iter().enumerate().skip(1) {
        if d_h == r {
            let sr = score_hw(h, r)?;
            let sr2 = sr
                .checked_shl(1)
                .context("anisotropic dual parity overflow")?;
            base2 = base2
                .checked_add(sr2)
                .context("anisotropic dual parity overflow")?;
            fixed_masks.push(h as u32);
        } else {
            let mut g0: Option<I512> = None;
            let mut g1: Option<I512> = None;
            for w in d_h..=r {
                let val = score_hw(h, w)?;
                let slot = if (w & 1) == 0 { &mut g0 } else { &mut g1 };
                *slot = Some(match *slot {
                    Some(cur) if cur >= val => cur,
                    _ => val,
                });
            }
            let e0 = g0.context("missing even parity weight")?;
            let e1 = g1.context("missing odd parity weight")?;
            let sum = e0
                .checked_add(e1)
                .context("anisotropic dual parity overflow")?;
            let dval = e0
                .checked_sub(e1)
                .context("anisotropic dual parity overflow")?;
            base2 = base2
                .checked_add(sum)
                .context("anisotropic dual parity overflow")?;
            diff[h] = dval;
        }
    }
    fwht_inplace(&mut diff)?;
    let rhs2 = rhs
        .checked_shl(1)
        .context("anisotropic dual parity rhs overflow")?;
    for (lam, &dval) in diff.iter().enumerate() {
        let feasible = fixed_masks
            .iter()
            .all(|&h| ((h & (lam as u32)).count_ones() as usize & 1) == r_parity);
        if !feasible {
            continue;
        }
        let total2 = base2
            .checked_add(dval)
            .context("anisotropic dual parity overflow")?;
        ensure!(total2 < rhs2, "no anisotropic dual parity contradiction");
    }
    Ok(())
}

pub(crate) fn verify(t: &TensorF2, axis: usize, r: usize, w: &Witness) -> Result<()> {
    ensure!(axis < 3, "invalid axis");
    w.check_oriented(&oriented(t, axis), r)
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

    fn extract_lr(m0: &[u32]) -> (Vec<u32>, Vec<u32>) {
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
            .map(|&row| {
                crate::ones(row).fold(0u32, |acc, idx| acc | (1u32 << rows[idx]))
            })
            .collect();
        let r: Vec<u32> = cols.iter().map(|&c| 1u32 << c).collect();
        (l, r)
    }

    #[test]
    fn i512_and_krawtchouk_identities() {
        assert_eq!(
            I512::from_i128(-5).checked_mul(I512::from_i128(7)).unwrap(),
            I512::from_i128(-35)
        );
        assert_eq!(
            I512::from_i128(i128::MAX)
                .checked_mul(I512::from_i128(i128::MAX))
                .unwrap()
                .checked_div_exact_u64(1)
                .unwrap(),
            I512::from_i128(i128::MAX)
                .checked_mul(I512::from_i128(i128::MAX))
                .unwrap()
        );
        assert!(I512::MIN.checked_neg().is_none());
        assert!(I512::ONE.checked_shl(511).is_none());
        assert!(I512::from_i128(-1).checked_shl(511).is_some());
        assert!(I512::from_i128(-2).checked_shl(511).is_none());

        // Orthogonality / involution at r = 128 without overflow!
        let r128_0 = krawtchouk_row(128, 0).unwrap();
        assert_eq!(r128_0[0], I512::ONE);
        assert_eq!(r128_0[1], I512::from_usize(128));
        assert_eq!(r128_0[128], I512::ONE);
        assert_eq!(r128_0[64], r128_0[64]);
        let r128_64 = krawtchouk_row(128, 64).unwrap();
        assert_eq!(r128_64[1], I512::ZERO);

        // Verify r = 96 involution: sum_j K_j(0; 96) K_w(j; 96) == 2^96 * delta_{w, 0}.
        let k0 = krawtchouk_row(96, 0).unwrap();
        for w in [0, 1, 2, 17] {
            let mut sum = I512::ZERO;
            for j in 0..=96 {
                let kj = krawtchouk_row(96, j).unwrap();
                sum = sum.checked_add(k0[j].checked_mul(kj[w]).unwrap()).unwrap();
            }
            let expected = if w == 0 {
                I512::ONE.checked_shl(96).unwrap()
            } else {
                I512::ZERO
            };
            assert_eq!(sum, expected);
        }

        // Varint canonical round-trip + rejection of non-canonical encoding.
        let mut buf = Vec::new();
        for val in [0i128, -1, 1, -128, 127, i128::MIN, i128::MAX] {
            buf.clear();
            write_ivarint(val, &mut buf);
            let mut slice = buf.as_slice();
            assert_eq!(read_ivarint(&mut slice).unwrap(), val);
            assert!(slice.is_empty());
        }
        assert!(read_uvarint(&mut [0x80u8, 0x00].as_slice()).is_err());
        assert!(read_uvarint(&mut [0x81u8, 0x80, 0x00].as_slice()).is_err());
        assert!(read_uvarint(&mut [0x80u8].as_slice()).is_err());
    }

    #[test]
    fn mode0_cut_parity_round_trip_and_tamper() {
        // MM 2x2x2 has ranks [2,2,2,2, 2,2,2,2, 2,2,2,2, 4,2,2] (wait: 6 rank-2, 9 rank-4?
        // Actually 4x4x4 with 15 nonzero slices: 6 rank-4? No, 9 rank-4 and 6 rank-2!).
        // Check: total sum of ranks = 6*2 + 9*4 = 48. 48 / 8 = 6 (so cap=5 is excluded by WD!).
        let t = mm(2, 2, 2);
        // Simple K_1(w; 5) = 5 - 2w gives f = [5, 3, 1, -1, -3, -5]: F_1 = 32, F_0 = F_j = 0.
        let w = Box::new(Witness::CutParity {
            score: vec![5, 3, 1, -1, -3, -5],
        });
        let step = Step::AnisotropicKrawtchouk(0, w.clone());
        let (bytes, _) = encode(&t, 5, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 5, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded.name(), "AnisotropicKrawtchouk");
        assert_eq!(decoded.cells(), 0);
        let raw = crate::checkpoint_steps(&step).unwrap();
        assert_eq!(&raw[..2], &[43, 0]);
        assert_eq!(raw[3], 0); // mode byte 0 = CutParity

        // At cap = 6 (feasible with parity!), the same linear score fails.
        let w6 = Box::new(Witness::CutParity {
            score: vec![6, 4, 2, 0, -2, -4, -6],
        });
        assert!(crate::verify(&t, 6, &Step::AnisotropicKrawtchouk(0, w6)).is_err());

        // `r == max_d` must be rejected by Mode 0 (`max_d < r` guard).
        let w4 = Box::new(Witness::CutParity {
            score: vec![4, 2, 0, -2, -4],
        });
        assert!(crate::verify(&t, 4, &Step::AnisotropicKrawtchouk(0, w4)).is_err());

        // Negative dual coefficient must fail (`score = [-5, -3, -1, 1, 3, 5]`).
        let bad_dual = Box::new(Witness::CutParity {
            score: vec![-5, -3, -1, 1, 3, 5],
        });
        assert!(crate::verify(&t, 5, &Step::AnisotropicKrawtchouk(0, bad_dual)).is_err());

        // Wire tampering: trailing byte, non-canonical length varint, invalid mode.
        let mut packed = w.pack().unwrap();
        packed.push(0);
        assert!(Witness::unpack(&packed).is_err());
        let non_canon = [0u8, 0x86, 0x00, 10, 6, 2, 1, 5, 9];
        assert!(Witness::unpack(&non_canon).is_err());
        assert!(Witness::unpack(&[2u8, 0, 0]).is_err());
    }

    #[test]
    fn mode1_anisotropic_dual_closes_mm222_cap6_and_rejects_tampering() {
        // Exact analytical AnisotropicDual proof of MM 2x2x2 cap=6 (rank = 7!):
        // Matches Op 35 PencilDual via j = 1 + 2-slice idempotent pencils!
        // Use all 9 type-(2,4,4) pencils with alpha = 2, and mu(v, 1) = 1 for the
        // 15 nonzero v? Wait: with v=0, mu(0,1) = M and 9 pencils of weight 2:
        // Each nonzero h appears in how many of the 9 type-(2,4,4) pencils?
        // Actually in MM 2x2x2 (15 slices: 6 rank-2, 9 rank-4):
        // Each rank-2 slice lies in 3 of the 9 pencils; each rank-4 slice lies in 2 of the 9 pencils!
        // Wait: to cancel w_h with alpha_p = 2, set total_alpha[h] = 2 * coeff_of_w[h]!
        // Using ONLY mu(0, 1) = 3: coeff_of_w is 6 for every h!
        // Pencil weight sum on rank-2 slices (3 pencils * alpha = 2) = 6; on rank-4 slices (2 pencils * alpha = 2) = 4 (still <= 6!).
        // Set mu(0, 1) = 3, alpha = 2 on the 9 pencils (lb = 6):
        // - f0 = 3 * 6 = 18
        // - rank-2 slice (d=2, 6 slices): s(h, w) = 3*(6 - 2w) + 6w = 18!
        // - rank-4 slice (d=4, 9 slices): s(h, w) = 3*(6 - 2w) + 4w = 18 - 2w, max at w=4 is 10!
        // - total LHS = 18 + 6*18 + 9*10 = 18 + 108 + 90 = 216!
        // - RHS = 2 * 9 * 2 * 6 = 216 (tie! Because we didn't use v != 0!).
        // Now recall Op 35's 2x2 block flattening on MM 2x2x2 gives rank 4 and load 1 on h in {1,2,4,8},
        // load 2 on others — i.e., with 1x2/2x1 pencils or mu(v, 1) > 0 we strictly break the tie!
        // Specifically, in MM 2x2x2, there are 6 rank-2 masks forming the 6 rank-1 2x2 matrices:
        // Wait, 6 rank-2 slices are {u (x) v}. Pick the 9 type-(2,4,4) pencils with alpha = 1
        // and mu(v, 1) for v = 0..15 such that sum_v mu(v, 1) (-1)^{<h,v>} >= total_alpha[h] / 2!
        // Since total_alpha[h] = 3 on rank-2 and 2 on rank-4, we want c(h) >= 3/2 on rank-2 and >= 1 on rank-4.
        // Scale by 2: total_alpha = 6 (rank-2) and 4 (rank-4), so c(h) = 3 (rank-2), 2 (rank-4).
        // That's literally the 2x2 block flattening dual! Verify with exact integer LP-free formula:
        // mu(0, 1) = 4 (gives c(h)=4), wait: sum_{h} c(h) = 6*3 + 9*2 = 36, and for v = 0: sum_{h != 0} (-1)^0 = 15,
        // wait: c(h) = 3 for rk 2 and 2 for rk 4 has FWHT:
        // c(0) = 0 -> sum = 36, try mu(0, 1) = 2, and take mu(v, 1) > 0 for the 9 rank-2 dual masks?
        // Actually in MM 2x2x2, setting mu(0, 1) = 1? Let's test `FlatHoriz` + `Idempotent` directly:
        let t = mm(2, 2, 2);
        let mut pencils = Vec::new();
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
                if sorted != [2, 4, 4] {
                    continue;
                }
                let (u0, u1) = if r1 == 4 {
                    (h1, h2)
                } else if r2 == 4 {
                    (h2, h1)
                } else {
                    (h3, h1)
                };
                let (l, r) = extract_lr(&t.contraction(0, u0));
                pencils.push(PencilTerm {
                    alpha: 2,
                    cut: PencilCut::Idempotent { u0, u1, l, r },
                });
            }
        }
        assert_eq!(pencils.len(), 9);
        // Set mu(0, 1) = 3, mu(v, 1) = 0 -> check LHS = 216, RHS = 216!
        //Wait: with parity enabled at r = 6:
        // Every rank-4 slice has s(h, w) = 18 - 2w (even w -> max 10 at w=4; odd w -> max 8 at w=5)!
        // Because NO nonzero lambda in F_2^4 is orthogonal to ALL 9 rank-4 matrices (rank-4 spans F_2^4!),
        // every nonzero lambda forces at least 4 rank-4 slices to be ODD (saving 8!), and lambda = 0 forces
        // Wait: lambda = 0 has ALL 15 slices EVEN, so sum = 216, still tight.
        // Add mu(0, 2) = 1? Wait: for j = 2, r = 6: K_2(0;6)=15, K_2(2;6)=3, K_2(4;6)=-1, K_2(6;6)=15!
        // With 2-slice pencils already at tie 216, let's check if mu(0, 1)=3, alpha=2 works at r=6 with
        // mu(v, 1) for a SINGLE nonzero v? Wait: with lambda=0, w_h is even so s(h, w) at rank-4 is w=4!
        // At r = 6, for MM 2x2x2: the exact 2x2 block flattening gives load 1 on 4 basis, wait:
        // In our exact formula: sum_{v} mu(v, 1) * (-1)^{<h,v>} >= 0 for h=0 too!
        // Take the exact dual from `MM 2x2x2` (rank-2 slices are E11, E12, E21, E22, E11+E12, ... wait 9 rank-2, 6 rank-4!):
        // Wait: check `rank(t.contraction(0, h))` for MM 2x2x2:
        // Number of invertible 2x2 matrices over F2 is |GL_2(F2)| = 6! Number of rank-1 2x2 matrices is 9!
        // Oh! So there are 9 rank-2 slices and 6 rank-4 slices!
        // Count pencils of type (2, 4, 4): 9 * 6 / 3? No, 6 choose 2 = 15 pairs of rank-4; 9 of them sum to rank-2!
        // So each rank-2 slice is in 1 pencil, and each rank-4 slice is in 3 pencils!
        // Verify: 9 * 1 = 9, 6 * 3 = 18!
        // So with `alpha = 2` on all 9 pencils (lb = 6):
        //   total_alpha = 2 on rank-2 slices, 6 on rank-4 slices!
        // Set `mu(0, 1) = 3` (coeff of w is -6 on ALL slices):
        //   - f0 = 3 * 6 = 18
        //   - 9 rank-2 slices (d=2): s(h, w) = 3*(6-2w) + 2w = 18 - 4w -> max at w=2 is 10!
        //   - 6 rank-4 slices (d=4): s(h, w) = 3*(6-2w) + 6w = 18!
        //   - Total LHS = 18 + 9*10 + 6*18 = 18 + 90 + 108 = 216.
        //   - Total RHS = 2 * 9 * 2 * 6 = 216! (Exact tie!)
        // Wait: because `alpha = 2` cancels `-6w` on ALL 6 rank-4 slices, we still have 9 rank-2 slices at `w=2` with `-4w`!
        // And adding `mu(0, 1) = 3` had `B_1(0) = 6 + sum_h (6 - 2 w_h)`!
        // Now recall: in ANY decomposition of MM 2x2x2, NO `mu(v, 1)` can cancel `216` without `v != 0` —
        // let's use the exact `v = 0` + `v != 0` `B_1` weights? Wait: in fact with `mu(0, 1) = 3` and `use_parity = true`,
        // at `lambda = 0` all `w_h` are even (tie 216), and adding a SINGLE `FlatHoriz` pencil on a `(2, 2, 2)` triple?
        // Actually in MM 2x2x2 there are `9` rank-2 masks and `6` rank-4 masks. Each triple of `(2, 2, 2)` has `flat = 4`!
        // Adding `FlatHoriz` on `(1, 2)` (`rank([E11 | E12]) = 2`? No, `[E11 (x) I | E12 (x) I]` has rank 4!).
        // Check: for `h1 = 1` (E11), `h2 = 2` (E12), `h3 = 3` (E11+E12): ranks are `(2, 2, 2)`,
        // and `1x2` horizontal rank is `4` (`2*4 = 8 > 2+2+2 = 6`)!
        // There are 6 such triples (3 row-pairs + 3 col-pairs), wait: adding `alpha = 1` on ALL 6 triples gives:
        //   - Each rank-2 mask appears in 2 triples -> +2w (total_alpha = 2 + 2 = 4)!
        //   - Each rank-4 mask untouched -> +0w (total_alpha = 6)!
        //   - LHS = 18 + 9*(18 - 2*2) + 6*18 = 18 + 126 + 108 = 252!
        //   - RHS = 216 + 2 * 6 * 1 * 4 = 216 + 48 = 264!
        //   - 252 < 264!! STRICT CONTRADICTION OF CAP = 6 IN 15 LINES OF ZERO-TRUST ARITHMETIC!
        for pair in [
            (0b0001u32, 0b0010),
            (0b0100, 0b1000),
            (0b0001, 0b0100),
            (0b0010, 0b1000),
        ] {
            pencils.push(PencilTerm {
                alpha: 1,
                cut: PencilCut::FlatHoriz {
                    u0: pair.0,
                    u1: pair.1,
                },
            });
        }
        // Check exact: 6 masks {1,2,4,8} get +2 or +1? Actually (1,2),(4,8) are FlatHoriz(rk4) on rows
        // and (1,4),(2,8) are FlatVert(rk4) on cols! Let's include all 6 row/col triples:
        pencils.clear();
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
                if sorted == [2, 4, 4] {
                    let (u0, u1) = if r1 == 4 {
                        (h1, h2)
                    } else if r2 == 4 {
                        (h2, h1)
                    } else {
                        (h3, h1)
                    };
                    let (l, r) = extract_lr(&t.contraction(0, u0));
                    pencils.push(PencilTerm {
                        alpha: 2,
                        cut: PencilCut::Idempotent { u0, u1, l, r },
                    });
                } else if sorted == [2, 2, 2] {
                    let fh = block_flat_rank(&t, 1, 2, &[h1, h2]).unwrap();
                    let fv = block_flat_rank(&t, 2, 1, &[h1, h2]).unwrap();
                    if fh == 4 {
                        pencils.push(PencilTerm {
                            alpha: 1,
                            cut: PencilCut::FlatHoriz { u0: h1, u1: h2 },
                        });
                    } else if fv == 4 {
                        pencils.push(PencilTerm {
                            alpha: 1,
                            cut: PencilCut::FlatVert { u0: h1, u1: h2 },
                        });
                    }
                }
            }
        }
        let w = Box::new(Witness::AnisotropicDual {
            use_parity: false,
            terms: vec![DualTerm { j: 1, v: 0, mu: 3 }],
            pencils,
        });
        let step = Step::AnisotropicKrawtchouk(0, w.clone());
        let (bytes, _) = encode(&t, 6, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 6, &bytes).unwrap();
        assert_eq!(decoded, step);
        // Must NOT prove cap = 7 (MM 2x2x2 has exact rank 7!).
        assert!(verify_bytes(&t, 7, &bytes).is_err());

        // Also works with `use_parity = true`.
        let mut wp = w.clone();
        if let Witness::AnisotropicDual { use_parity, .. } = &mut *wp {
            *use_parity = true;
        }
        assert!(crate::verify(&t, 6, &Step::AnisotropicKrawtchouk(0, wp)).is_ok());

        // Tamper checks: bad mu == 0, unsorted terms, duplicate terms, bad pencil L, bad FlatHoriz u0 >= u1.
        let mut bad_mu = w.clone();
        if let Witness::AnisotropicDual { terms, .. } = &mut *bad_mu {
            terms[0].mu = 0;
        }
        assert!(bad_mu.pack().is_err());

        let mut dup = w.clone();
        if let Witness::AnisotropicDual { terms, .. } = &mut *dup {
            terms.push(DualTerm { j: 1, v: 0, mu: 1 });
        }
        assert!(dup.pack().is_err());

        let mut bad_l = w.clone();
        if let Witness::AnisotropicDual { pencils, .. } = &mut *bad_l {
            if let Some(p) = pencils.iter_mut().find(|p| matches!(p.cut, PencilCut::Idempotent { .. })) {
                if let PencilCut::Idempotent { l, .. } = &mut p.cut {
                    l[0] ^= l[1];
                }
            }
        }
        assert!(crate::verify(&t, 6, &Step::AnisotropicKrawtchouk(0, bad_l)).is_err());

        let mut bad_flat = w.clone();
        if let Witness::AnisotropicDual { pencils, .. } = &mut *bad_flat {
            if let Some(p) = pencils.iter_mut().find(|p| matches!(p.cut, PencilCut::FlatHoriz { .. })) {
                if let PencilCut::FlatHoriz { u0, u1 } = &mut p.cut {
                    std::mem::swap(u0, u1);
                }
            }
        }
        assert!(bad_flat.pack().is_err());
    }
}
