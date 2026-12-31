//! Fast binary arithmetic. No target features are required at process startup.
use super::TensorF2;
pub mod affinity;
#[cfg(target_arch = "x86_64")]
mod rank_lanes;
use sudriter_cert::insert;

pub trait SliceBits: Copy + Default + Eq + std::ops::BitXorAssign {
    const WIDTH: usize;
    fn bit(i: usize) -> Self;
    fn low(self) -> usize;
    fn as_u128(self) -> u128;
}
macro_rules! bits {
    ($t:ty) => {
        impl SliceBits for $t {
            const WIDTH: usize = <$t>::BITS as usize;
            #[inline]
            fn bit(i: usize) -> Self {
                1 << i
            }
            #[inline]
            fn low(self) -> usize {
                self.trailing_zeros() as usize
            }
            #[inline]
            fn as_u128(self) -> u128 {
                self as u128
            }
        }
    };
}
bits!(u64);
bits!(u128);
pub fn pack<B: SliceBits>(t: &TensorF2) -> Vec<B> {
    assert!(t.bits.len() <= B::WIDTH);
    let mut rows = vec![B::default(); t.dims[2]];
    for (i, &v) in t.bits.iter().enumerate() {
        for k in sudriter_cert::ones(v) {
            rows[k] ^= B::bit(i)
        }
    }
    rows
}
pub fn slice_rank<B: SliceBits>(t: &TensorF2) -> usize {
    let mut piv = [B::default(); 128];
    let mut k = 0;
    for mut x in pack::<B>(t) {
        while x != B::default() {
            let i = x.low();
            if piv[i] == B::default() {
                piv[i] = x;
                k += 1;
                break;
            }
            x ^= piv[i]
        }
    }
    k
}
pub fn output_rank(t: &TensorF2) -> usize {
    match t.bits.len() {
        0..=64 => slice_rank::<u64>(t),
        65..=128 => slice_rank::<u128>(t),
        _ => sudriter_cert::rank(t.bits.iter().copied()),
    }
}
pub fn span(t: &TensorF2, r: usize) -> Option<usize> {
    let [a, b, c] = t.dims;
    if c > 18 || a * b > 128 || r < c || r - c >= 6 || 1usize << (r - c) > r {
        return None;
    }
    #[cfg(target_arch = "x86_64")]
    {
        let mut p = [0u32; 32];
        let mut k = 0;
        let ids = std::array::from_fn::<_, 18, _>(|i| i);
        let success = rank_lanes::visit512(t, &ids[..c], |prefix, lanes| {
            for j in sudriter_cert::ones(lanes) {
                k += insert(&mut p, prefix | j as u32) as usize
            }
            false
        });
        if success.is_some() {
            return Some(k);
        }
    }
    sudriter_cert::low_span(t, r)
}
/// Extract selected coordinates in increasing order.
pub fn extract(word: u64, mut mask: u64) -> u64 {
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("bmi2") {
        // SAFETY: checked at runtime.
        return unsafe { std::arch::x86_64::_pext_u64(word, mask) };
    }
    let mut v = 0;
    let mut j = 0;
    while mask != 0 {
        v |= ((word >> mask.trailing_zeros()) & 1) << j;
        mask &= mask - 1;
        j += 1
    }
    v
}
pub fn xor_row(dst: &mut [u64], src: &[u64]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && is_x86_feature_detected!("avx2") {
        // SAFETY: checked feature and equal lengths.
        return unsafe { xor256(dst, src) };
    }
    for (x, y) in dst.iter_mut().zip(src) {
        *x ^= y
    }
}
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn xor256(dst: &mut [u64], src: &[u64]) {
    use std::arch::x86_64::*;
    let n = dst.len() / 4 * 4;
    for (a, b) in dst
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(src.as_chunks::<4>().0)
    {
        // SAFETY: unaligned load/store on exactly four words each.
        unsafe {
            let x = _mm256_loadu_si256(a.as_ptr().cast());
            let y = _mm256_loadu_si256(b.as_ptr().cast());
            _mm256_storeu_si256(a.as_mut_ptr().cast(), _mm256_xor_si256(x, y));
        }
    }
    for i in n..dst.len() {
        dst[i] ^= src[i]
    }
}
/// 64-byte-aligned 512-bit (8 × `u64`) bit-vector block for AVX-512 `VPXORQ`.
#[repr(align(64))]
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct AlignedBlock512(pub [u64; 8]);

/// Portable scalar XOR of two 512-bit-aligned row buffers: `dst[i] ^= src[i]`.
pub fn xor_rows_scalar(dst: &mut [AlignedBlock512], src: &[AlignedBlock512]) {
    assert_eq!(dst.len(), src.len());
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        for k in 0..8 {
            d.0[k] ^= s.0[k];
        }
    }
}

/// Zen 4 AVX-512 XOR of two 64-byte-aligned row buffers using `_mm512_xor_si512` (`VPXORQ`).
///
/// # Safety
/// Caller must ensure `avx512f` is supported on the current CPU.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
pub unsafe fn xor_rows_avx512(dst: &mut [AlignedBlock512], src: &[AlignedBlock512]) {
    use std::arch::x86_64::*;
    assert_eq!(dst.len(), src.len());
    let n = dst.len();
    for i in 0..n {
        let d_ptr = unsafe { dst.get_unchecked_mut(i).0.as_mut_ptr() as *mut __m512i };
        let s_ptr = unsafe { src.get_unchecked(i).0.as_ptr() as *const __m512i };
        let vd = unsafe { _mm512_load_si512(d_ptr) };
        let vs = unsafe { _mm512_load_si512(s_ptr) };
        let res = _mm512_xor_si512(vd, vs);
        unsafe { _mm512_store_si512(d_ptr, res) };
    }
}

/// Dispatch row XOR to AVX-512 `VPXORQ` when available, else portable scalar.
#[inline]
pub fn xor_rows(dst: &mut [AlignedBlock512], src: &[AlignedBlock512]) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512f") {
            unsafe {
                xor_rows_avx512(dst, src);
            }
            return;
        }
    }
    xor_rows_scalar(dst, src);
}
