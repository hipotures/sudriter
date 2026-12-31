//! Enumerate combinations of independent binary matrices, 32 per batch.
//! The low five coefficient bits select SIMD lanes. A Gray walk updates
//! the remaining coefficients with one slice XOR per batch.

use super::TensorF2;
use std::arch::x86_64::*;

/// The callback receives the high coefficient bits and a mask of lanes of
/// rank at most two. It returns true to stop. None requests scalar fallback.
pub(super) fn visit512(
    t: &TensorF2,
    ids: &[usize],
    mut emit: impl FnMut(u32, u32) -> bool,
) -> Option<()> {
    let [a, b, _] = t.dims;
    if !(5..=18).contains(&ids.len())
        || a > 16
        || b > 16
        || !is_x86_feature_detected!("avx512f")
        || !is_x86_feature_detected!("avx512bw")
    {
        return None;
    }
    let mut slices = [[0u16; 16]; 18];
    for (&k, slice) in ids.iter().zip(&mut slices) {
        for (row, dst) in t.bits.chunks_exact(b).zip(slice) {
            for (j, &word) in row.iter().enumerate() {
                *dst |= (((word >> k) & 1) as u16) << j;
            }
        }
    }
    let slices = &slices[..ids.len()];
    // SAFETY: both target features were checked. Extra rows are zero,
    // so padding to the next specialization preserves the matrix rank.
    unsafe {
        match a {
            1..=4 => batches::<4>(slices, &mut emit),
            5 => batches::<5>(slices, &mut emit),
            6 => batches::<6>(slices, &mut emit),
            7..=8 => batches::<8>(slices, &mut emit),
            _ => batches::<16>(slices, &mut emit),
        }
    }
    Some(())
}

#[target_feature(enable = "avx512f,avx512bw")]
unsafe fn batches<const A: usize>(slices: &[[u16; 16]], emit: &mut impl FnMut(u32, u32) -> bool) {
    let zero = _mm512_setzero_si512();
    let mut rows = [zero; A];
    for (i, row) in rows.iter_mut().enumerate() {
        let mut lanes = [0u16; 32];
        for lane in 1usize..32 {
            lanes[lane] = lanes[lane & (lane - 1)] ^ slices[lane.trailing_zeros() as usize][i];
        }
        // SAFETY: the source is exactly 64 bytes, with no alignment requirement.
        *row = unsafe { _mm512_loadu_si512(lanes.as_ptr().cast()) };
    }
    for step in 0usize..(1 << (slices.len() - 5)) {
        if step != 0 {
            let slice = &slices[5 + step.trailing_zeros() as usize];
            for (row, &delta) in rows.iter_mut().zip(slice) {
                *row = _mm512_xor_si512(*row, _mm512_set1_epi16(delta as i16));
            }
        }
        let mut ok = if step == 0 { !1u32 } else { u32::MAX };
        let mut x = rows[0];
        let mut y = zero;
        // x and y store the first two independent rows in each lane.
        // A third row outside {0,x,y,x+y} permanently clears that lane.
        for &r in &rows[1..] {
            x = _mm512_mask_mov_epi16(x, _mm512_cmpeq_epi16_mask(x, zero), r);
            let outside = _mm512_cmpneq_epi16_mask(r, zero) & _mm512_cmpneq_epi16_mask(r, x);
            y = _mm512_mask_mov_epi16(y, outside & _mm512_cmpeq_epi16_mask(y, zero), r);
            ok &= !(outside
                & _mm512_cmpneq_epi16_mask(r, y)
                & _mm512_cmpneq_epi16_mask(r, _mm512_xor_si512(x, y)));
        }
        if ok != 0 && emit(((step ^ (step >> 1)) << 5) as u32, ok) {
            return;
        }
    }
}
