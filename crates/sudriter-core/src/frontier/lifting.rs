//! Resumable lifting along one quotient edge. The kernel slice is a binary
//! matrix. Changing a single fiber coefficient XORs one outer product into it.
//! Failure only describes the search for this particular child decomposition.
use crate::{Budget, TensorF2, Term, ones, valid};
use sudriter_cert::insert;

mod exact;
pub use exact::{OneSlot, one_slot};

/// A completed decision about a single supplied quotient decomposition.
/// None of these outcomes can close a quotient direction as UNSAT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FiberDecision {
    Model,
    Minor,
    Infeasible,
}

pub struct Chunk {
    pub model: Option<Vec<Term>>,
    /// First unexamined index. A successful lift needs no further work.
    pub next: Option<u64>,
    /// Minimum observed kernel rank, or usize::MAX when no rank was measured.
    pub residual: usize,
    /// Only populated when one extra term suffices to define the whole search.
    pub one_slot: Option<FiberDecision>,
}

// A full 64-term search fits the cursor space, including its last index.
// Larger models use disjoint windows. The remaining factors use the section
// with zero pivot coordinate. All returned witnesses are checked in full.
const WINDOW: usize = 20;

pub(super) fn valid_cursor(n: usize, offset: u64) -> bool {
    if n <= 64 {
        return u128::from(offset) < 1u128 << n;
    }
    let first = (offset >> WINDOW) as u128 * WINDOW as u128;
    first < n as u128 && (offset & ((1 << WINDOW) - 1)) < (1 << WINDOW.min(n - first as usize))
}

#[inline]
fn gray(i: u64) -> u64 {
    i ^ (i >> 1)
}

#[inline]
fn update(rows: &mut [u32], products: &[[u32; 2]], mut changes: u64) {
    while changes != 0 {
        let [y, z] = products[changes.trailing_zeros() as usize];
        for i in ones(y) {
            rows[i] ^= z;
        }
        changes &= changes - 1;
    }
}

#[inline]
fn capped_rank(rows: &[u32], cap: usize) -> usize {
    let mut pivots = [0; 32];
    let mut n = 0;
    for &row in rows {
        n += insert(&mut pivots, row) as usize;
        if n >= cap {
            break;
        }
    }
    n
}

// On an aligned group of 32 consecutive Gray codes the low-bit differences
// are independent of the group index. Construct their matrix deltas once.
#[cfg(target_arch = "x86_64")]
fn lane_deltas(products: &[[u32; 2]]) -> [[u16; 32]; 16] {
    let mut deltas = [[0u16; 32]; 16];
    for (bit, &[y, z]) in products.iter().take(5).enumerate() {
        for row in ones(y) {
            for (lane, delta) in deltas[row].iter_mut().enumerate() {
                if (gray(lane as u64) >> bit) & 1 != 0 {
                    *delta ^= z as u16;
                }
            }
        }
    }
    deltas
}

/// Eliminate one pivot per nonzero row independently in each lane.
///
/// # Safety
/// Caller checks AVX-512F and AVX-512BW, and bounds both dimensions by 16.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
unsafe fn ranks32(base: &[u32], deltas: &[[u16; 32]; 16]) -> [u16; 32] {
    use std::arch::x86_64::*;
    let zero = _mm512_setzero_si512();
    let mut rows = [zero; 16];
    let mut counts = zero;
    for (i, &v) in base.iter().enumerate() {
        // SAFETY: Each row stores exactly 32 words of 16 bits.
        let delta = unsafe { _mm512_loadu_si512(deltas[i].as_ptr().cast()) };
        rows[i] = _mm512_xor_si512(_mm512_set1_epi16(v as i16), delta);
    }
    let mut tail = &mut rows[..base.len()];
    while let Some((&mut p, rest)) = tail.split_first_mut() {
        let live = _mm512_cmpneq_epi16_mask(p, zero);
        counts = _mm512_mask_add_epi16(counts, live, counts, _mm512_set1_epi16(1));
        let bit = _mm512_and_si512(p, _mm512_sub_epi16(zero, p));
        for q in &mut *rest {
            let eliminate = _mm512_test_epi16_mask(*q, bit);
            *q = _mm512_mask_mov_epi16(*q, eliminate, _mm512_xor_si512(*q, p));
        }
        tail = rest;
    }
    let mut result = [0u16; 32];
    // SAFETY: The result buffer holds exactly 64 bytes.
    unsafe { _mm512_storeu_si512(result.as_mut_ptr().cast(), counts) };
    result
}

/// Two groups of 16 lanes using the same delta table as the AVX-512 path.
///
/// # Safety
/// Caller checks AVX2 and bounds both matrix dimensions by 16.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn ranks_avx2(base: &[u32], deltas: &[[u16; 32]; 16]) -> [u16; 32] {
    use std::arch::x86_64::*;
    let zero = _mm256_setzero_si256();
    let mut result = [0u16; 32];
    for start in [0, 16] {
        let mut rows = [zero; 16];
        for (i, &word) in base.iter().enumerate() {
            // SAFETY: Each half contains exactly 16 words.
            let delta = unsafe { _mm256_loadu_si256(deltas[i][start..].as_ptr().cast()) };
            rows[i] = _mm256_xor_si256(_mm256_set1_epi16(word as i16), delta);
        }
        let mut counts = zero;
        let mut tail = &mut rows[..base.len()];
        while let Some((&mut p, rest)) = tail.split_first_mut() {
            let empty = _mm256_cmpeq_epi16(p, zero);
            counts = _mm256_add_epi16(counts, _mm256_andnot_si256(empty, _mm256_set1_epi16(1)));
            let bit = _mm256_and_si256(p, _mm256_sub_epi16(zero, p));
            for q in &mut *rest {
                let keep = _mm256_cmpeq_epi16(_mm256_and_si256(*q, bit), zero);
                *q = _mm256_xor_si256(*q, _mm256_andnot_si256(keep, p));
            }
            tail = rest;
        }
        // SAFETY: Both destinations have room for 16 words.
        unsafe { _mm256_storeu_si256(result[start..].as_mut_ptr().cast(), counts) };
    }
    result
}

struct Edge<'a> {
    parent: &'a TensorF2,
    cap: usize,
    axis: usize,
    row: usize,
    col: usize,
    x: u32,
    pivot: u32,
    terms: &'a [Term],
}

impl<'a> Edge<'a> {
    fn new(parent: &'a TensorF2, axis: usize, x: u32, terms: &'a [Term], cap: usize) -> Self {
        Self {
            parent,
            axis,
            x,
            terms,
            cap,
            // Contraction returns the two surviving axes in their original order.
            row: usize::from(axis == 0),
            col: if axis == 2 { 1 } else { 2 },
            pivot: x & x.wrapping_neg(),
        }
    }

    /// Undo the quotient's deleted pivot coordinate.
    fn section(&self) -> Vec<Term> {
        let low = self.pivot - 1;
        let mut out = self.terms.to_vec();
        for v in &mut out {
            let y = v[self.axis];
            v[self.axis] = (y & low) | ((y & !low) << 1);
        }
        out
    }

    /// Eliminate the residual into rank-one matrices with the kernel
    /// direction on the missing axis.
    fn restore(&self, first: usize, mut choice: u64, mut rows: Vec<u32>) -> Option<Vec<Term>> {
        let mut out = self.section();
        while choice != 0 {
            out[first + choice.trailing_zeros() as usize][self.axis] ^= self.x;
            choice &= choice - 1;
        }
        while let Some(&v) = rows.iter().find(|&&v| v != 0) {
            let bit = v & v.wrapping_neg();
            let mut product = [0; 3];
            product[self.axis] = self.x;
            product[self.col] = v;
            for (i, row) in rows.iter_mut().enumerate() {
                if *row & bit != 0 {
                    *row ^= v;
                    product[self.row] |= 1 << i;
                }
            }
            out.push(product);
        }
        (out.len() <= self.cap && self.parent.verified(&out)).then_some(out)
    }
}

/// Choose the zero section of the quotient and complete its kernel slice
/// without a rank target. Transporting this parent and projecting back along
/// the transformed direction removes exactly the added kernel terms.
pub(super) fn orbit_parent(t: &TensorF2, axis: usize, x: u32, w: &[Term]) -> Option<Vec<Term>> {
    let edge = Edge::new(t, axis, x, w, usize::MAX);
    edge.restore(0, 0, t.contraction(axis, edge.pivot))
}

/// Try the exact one-slot decision on a fresh lift when its directional
/// systems fit in one work unit. A saved cursor always resumes Gray order.
pub fn lift_chunk(
    t: &TensorF2,
    axis: usize,
    x: u32,
    w: &[Term],
    r: usize,
    offset: u64,
    b: &Budget,
) -> Chunk {
    if r.checked_sub(w.len()) == Some(1) && offset == 0 && axis < 3 {
        let edge = Edge::new(t, axis, x, w, r);
        let width = t.dims[edge.row].min(t.dims[edge.col]);
        // A shorter Gray traversal also decides the entire fiber.
        if width <= 32 && width <= w.len() && (1u64 << width) <= b.nodes as u64 {
            // A local time slice can expire during elimination. Reserve one
            // Gray choice so the next slice always has a genuine cursor.
            let mut first = lift_gray(t, axis, x, w, r, 0, &b.limited(1));
            if first.next == Some(1) {
                let base = t.contraction(axis, edge.pivot);
                let decision = match exact::solve(&edge, &base, &b.limited(b.nodes - 1)) {
                    OneSlot::Model(model) => {
                        first.residual = model.len() - w.len();
                        first.model = Some(model);
                        FiberDecision::Model
                    }
                    OneSlot::Minor => FiberDecision::Minor,
                    OneSlot::Infeasible => FiberDecision::Infeasible,
                    OneSlot::Incomplete => return first,
                };
                first.next = None;
                first.one_slot = Some(decision);
            }
            return first;
        }
    }
    lift_gray(t, axis, x, w, r, offset, b)
}

/// Search at most b.nodes binary fiber choices, starting at an arbitrary
/// saved offset. The input terms must be in the raw quotient coordinates.
/// Empty or invalid candidates cannot establish a negative result.
pub fn lift_gray(
    t: &TensorF2,
    axis: usize,
    x: u32,
    w: &[Term],
    r: usize,
    offset: u64,
    b: &Budget,
) -> Chunk {
    let mut result = Chunk {
        model: None,
        next: None,
        residual: usize::MAX,
        one_slot: None,
    };
    if axis >= 3
        || t.validate().is_err()
        || t.dims[axis] < 2
        || !valid(x, t.dims[axis])
        || w.len() > r
        || !t.quotient(axis, x).verified(w)
    {
        return result;
    }
    let edge = Edge::new(t, axis, x, w, r);
    let (row, col) = (edge.row, edge.col);
    let base = t.contraction(axis, edge.pivot);
    let goal = r - w.len();
    let width = if w.len() > 64 { WINDOW } else { w.len() };
    let mut cursor = u128::from(offset);
    let end = cursor + b.nodes as u128;
    loop {
        // u128 keeps the exclusive endpoint 2^64 representable.
        let page = cursor >> width;
        let first = page * width as u128;
        if page != 0 && (w.len() <= 64 || first >= w.len() as u128) {
            return result;
        }
        let first = first as usize;
        let count = width.min(w.len() - first);
        let start = page << width;
        let last = start + (1u128 << count);
        if cursor >= last {
            return result;
        }
        if cursor >= end || b.expired() {
            result.next = Some(cursor as u64);
            return result;
        }
        let mut products = [[0u32; 2]; 64];
        for (pair, v) in products.iter_mut().zip(&w[first..first + count]) {
            *pair = [v[row], v[col]];
        }
        let products = &products[..count];
        let mut rows = base.clone();
        let limit = last.min(end);
        let mut active = 0;
        #[cfg(target_arch = "x86_64")]
        let wide = is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw");
        #[cfg(target_arch = "x86_64")]
        let lanes = (b.optimized
            && limit - cursor >= 32
            && t.dims[row] <= 16
            && t.dims[col] <= 16
            && (wide || is_x86_feature_detected!("avx2")))
        .then(|| lane_deltas(products));
        while cursor < limit {
            if cursor & 63 == 0 && b.expired() {
                result.next = Some(cursor as u64);
                return result;
            }
            let index = (cursor - start) as u64;
            let choice = gray(index);
            update(&mut rows, products, active ^ choice);
            active = choice;
            #[cfg(target_arch = "x86_64")]
            if let Some(deltas) = lanes.as_ref()
                && index & 31 == 0
                && limit - cursor >= 32
            {
                // SAFETY: The dispatch above checks dimensions and CPU features.
                let ranks = unsafe {
                    if wide {
                        ranks32(&rows, deltas)
                    } else {
                        ranks_avx2(&rows, deltas)
                    }
                };
                for (lane, k) in ranks.into_iter().enumerate() {
                    result.residual = result.residual.min(k as usize);
                    if k as usize <= goal {
                        let delta = gray(lane as u64);
                        update(&mut rows, products, delta);
                        result.model = edge.restore(first, choice ^ delta, rows);
                        if goal == 1 && result.model.is_some() {
                            result.one_slot = Some(FiberDecision::Model);
                        }
                        return result;
                    }
                }
                cursor += 32;
                continue;
            }
            result.residual = result.residual.min(capped_rank(&rows, result.residual));
            if result.residual <= goal {
                result.model = edge.restore(first, choice, rows);
                if goal == 1 && result.model.is_some() {
                    result.one_slot = Some(FiberDecision::Model);
                }
                return result;
            }
            cursor += 1;
        }
        if cursor == last && first + count == w.len() {
            if goal == 1 && offset == 0 && w.len() <= 64 {
                result.one_slot = Some(FiberDecision::Infeasible);
            }
            return result;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{sync::atomic::Ordering, time::Duration};

    fn budget(nodes: usize) -> Budget {
        Budget::new(nodes, Duration::from_secs(30))
    }

    // The projected terms occupy distinct matrix entries. A final kernel
    // product occupies an independent row and column. Only the prescribed
    // fiber choices can leave a residual of rank one.
    fn example(axis: usize, x: u32, n: usize, choices: u128) -> (TensorF2, Vec<Term>) {
        let mut dims = [10; 3];
        dims[axis] = 32;
        let mut t = TensorF2::zero(dims);
        let mut w = Vec::new();
        let section = if x == 1 << 31 { 1 << 30 } else { 1 << 31 };
        for i in 0..n {
            let mut product = [0; 3];
            product[axis] = 1 << 30;
            product[(axis + 1) % 3] = 1 << (i / 9);
            product[(axis + 2) % 3] = 1 << (i % 9);
            w.push(product);
            product[axis] = section ^ if choices >> i & 1 == 0 { 0 } else { x };
            t.add(product);
        }
        let mut extra = [1 << 9; 3];
        extra[axis] = x;
        t.add(extra);
        assert!(t.quotient(axis, x).verified(&w));
        (t, w)
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn both_simd_dispatches_match_the_same_gray_batch() {
        let base: [u32; 16] = std::array::from_fn(|i| (0x9571u16.rotate_left(i as u32)) as u32);
        let products = [
            [5, 4],
            [0x808, 0x40],
            [7, 19],
            [0x8001, 0x8002],
            [0xffff, 31],
        ];
        let deltas = lane_deltas(&products);
        let reference: [u16; 32] = std::array::from_fn(|i| {
            let mut rows = base;
            update(&mut rows, &products, gray(i as u64));
            crate::rank(rows) as u16
        });
        if is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 is present and the matrix fits in 16 × 16.
            assert_eq!(unsafe { ranks_avx2(&base, &deltas) }, reference);
        }
        if is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") {
            // SAFETY: Both features are present and the matrix fits in 16 × 16.
            assert_eq!(unsafe { ranks32(&base, &deltas) }, reference);
        }
    }

    #[test]
    fn unaligned_resume_finds_the_same_lift_on_all_axes() {
        for (axis, x) in [1 << 31, 0x80000005, u32::MAX].into_iter().enumerate() {
            let (t, w) = example(axis, x, 12, gray(193) as u128);
            let mut b = budget(161);
            let first = lift_chunk(&t, axis, x, &w, 13, 0, &b);
            assert!(first.model.is_none());
            assert!(first.residual > 1);
            assert_eq!(first.next, Some(161));
            let hit = lift_chunk(&t, axis, x, &w, 13, first.next.unwrap(), &b);
            assert_eq!(hit.next, None);
            assert_eq!(hit.residual, 1);
            let terms = hit.model.unwrap();
            assert_eq!(terms.len(), 13);
            assert!(t.verified(&terms));
            b.optimized = false;
            b.nodes = 194;
            let scalar = lift_chunk(&t, axis, x, &w, 13, 0, &b);
            assert_eq!(scalar.model, Some(terms));
        }
    }

    #[test]
    fn high_offsets_and_partial_windows_preserve_all_terms() {
        for (n, index) in [
            (33, (1u64 << 33) - 1),
            (64, u64::MAX),
            (66, (3 << WINDOW) + 63),
        ] {
            let (t, w) = example(2, 1 << 31, n, 1u128 << (n - 1));
            let before = lift_chunk(&t, 2, 1 << 31, &w, n + 1, index - 1, &budget(1));
            assert_eq!(before.next, Some(index));
            let last = lift_chunk(&t, 2, 1 << 31, &w, n + 1, index, &budget(1));
            assert!(t.verified(&last.model.unwrap()));
            let denied = lift_chunk(&t, 2, 1 << 31, &w, n, index, &budget(1));
            assert_eq!(denied.residual, 1);
            assert!(denied.model.is_none());
            assert_eq!(denied.next, None);
        }
    }

    #[test]
    fn two_edges_restore_a_root_with_wide_matrix_rows() {
        let mut t = TensorF2::zero([32, 6, 32]);
        for i in 0..4 {
            t.add([1 << (31 - i), 1 << i, 1 << (31 - i)]);
        }
        let child = t.quotient(2, 1 << 31);
        let leaf = child.quotient(1, 2);
        let b = budget(8);
        let first = lift_chunk(&child, 1, 2, &leaf.terms(), 3, 0, &b)
            .model
            .unwrap();
        assert_eq!(first.len(), 3);
        assert!(child.verified(&first));
        let root = lift_chunk(&t, 2, 1 << 31, &first, 4, 0, &b).model.unwrap();
        assert_eq!(root.len(), 4);
        assert!(t.verified(&root));
    }

    #[test]
    fn cancellation_and_bad_quotient_are_distinct() {
        let (t, mut w) = example(1, 3, 5, 0);
        let b = budget(32);
        b.stop.store(true, Ordering::Release);
        let cancelled = lift_chunk(&t, 1, 3, &w, 6, 12, &b);
        assert_eq!(cancelled.next, Some(12));
        assert_eq!(cancelled.residual, usize::MAX);
        w[0][1] ^= 1;
        let bad = lift_chunk(&t, 1, 3, &w, 6, 0, &budget(32));
        assert!(bad.model.is_none());
        assert_eq!(bad.next, None);
        assert_eq!(bad.residual, usize::MAX);
    }
}
