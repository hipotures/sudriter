//! Mandatory affine covers and reversible changes of quotient coordinates.
use crate::*;
use std::cmp::Reverse;

// SDT v2 accepts at most 1024 children of a single Cover.
const MAX_AXIS: usize = 11;

// With f(x) = -1 for excluded directions and a large positive penalty for
// blocked ones, (Wf(0) - Wf(h))/2 equals the cost adjustment over h.x = 1.
// The two sets may contain duplicates. A blocked direction always wins.
fn adjustments(cost: &mut [i32], excluded: &[u32], blocked: &[u32]) {
    cost.fill(0);
    if excluded.is_empty() && blocked.is_empty() {
        return;
    }
    let penalty = cost.len() as i32;
    for &x in excluded {
        cost[x as usize] = -1;
    }
    for &x in blocked {
        cost[x as usize] = penalty;
    }
    let mut width = 1;
    while width < cost.len() {
        for pair in cost.chunks_exact_mut(2 * width) {
            let (left, right) = pair.split_at_mut(width);
            for (a, b) in left.iter_mut().zip(right) {
                (*a, *b) = (*a + *b, *a - *b);
            }
        }
        width *= 2;
    }
}

/// Prefer the fewest open children even when another contraction has
/// higher rank. A quotient with a verified model can never close by UNSAT.
pub(super) fn choose_cover(
    t: &TensorF2,
    excluded: &[Vec<u32>; 3],
    blocked: &[Vec<u32>; 3],
) -> Option<(usize, u32)> {
    let mut best = (usize::MAX, Reverse(0), 0, 0);
    let mut costs = [0i32; 1 << MAX_AXIS];
    for (a, n) in t.dims.into_iter().enumerate() {
        if !(2..=MAX_AXIS).contains(&n) {
            continue;
        }
        let size = 1usize << n;
        let width = size / 2;
        let least = width.saturating_sub(excluded[a].len());
        let height = t.dims[usize::from(a == 0)];
        let max_rank = height.min(t.dims[if a == 2 { 1 } else { 2 }]);
        if (least, Reverse(max_rank), a) >= (best.0, best.1, best.2) {
            continue;
        }
        adjustments(&mut costs[..size], &excluded[a], &blocked[a]);

        // Walk all contractions in Gray order. Build the unit slices once,
        // then update a single matrix on the stack without allocating.
        let mut units = [[0u32; 32]; MAX_AXIS];
        for (i, row) in t.bits.chunks_exact(t.dims[1]).enumerate() {
            match a {
                0 => units[i][..height].copy_from_slice(row),
                1 => {
                    for (dst, &x) in units.iter_mut().zip(row) {
                        dst[i] = x;
                    }
                }
                _ => {
                    for (j, &x) in row.iter().enumerate() {
                        for k in ones(x) {
                            units[k][i] |= 1 << j;
                        }
                    }
                }
            }
        }
        let mut rows = [0u32; 32];
        for step in 1..size {
            let h = step ^ (step >> 1);
            let delta = &units[step.trailing_zeros() as usize];
            for (v, &x) in rows[..height].iter_mut().zip(delta) {
                *v ^= x;
            }
            let open = (width as i32 + (costs[0] - costs[h]) / 2) as usize;
            if open > width || (open, Reverse(max_rank), a, h) >= best {
                continue;
            }
            let r = rank(rows[..height].iter().copied());
            if r != 0 {
                best = best.min((open, Reverse(r), a, h));
            }
        }
    }
    (best.3 != 0).then_some((best.2, best.3 as u32))
}

// Each swap exchanges its argument with axis 2, as in the checker.
// Shortest paths come first to avoid padding proofs of symmetric tensors.
const ORDERS: [([usize; 3], &[u8]); 6] = [
    ([0, 1, 2], &[]),
    ([2, 1, 0], &[0]),
    ([0, 2, 1], &[1]),
    ([2, 0, 1], &[0, 1]),
    ([1, 2, 0], &[1, 0]),
    ([1, 0, 2], &[0, 1, 0]),
];

#[derive(Debug)]
pub(super) struct Transport {
    // An empty basis means the original axis is unchanged. Otherwise the
    // reduced basis gives a section of the pivot-coordinate projection.
    sections: [Vec<u32>; 3],
    order: usize,
}

fn pivots(basis: &[u32]) -> impl Iterator<Item = u32> + '_ {
    basis.iter().map(|x| 1u32 << x.trailing_zeros())
}

impl Transport {
    /// Depth and raw SDT bytes of the exact wrapper chain emitted by proof().
    pub(super) fn prefix_cost(&self) -> (usize, usize) {
        let swaps = ORDERS[self.order].1.len();
        let mut objects = swaps;
        let mut bytes = 2 * swaps;
        for basis in self.sections.iter().filter(|v| !v.is_empty()) {
            objects += 1;
            // Project opcode, axis, single-byte length and pivot vectors.
            bytes += 3 + pivots(basis)
                .map(|p| super::graph::varint(p as usize))
                .sum::<usize>();
        }
        (objects, bytes)
    }

    /// Turn a canonical child proof into a proof about the raw quotient.
    pub(super) fn proof(&self, mut p: Step) -> Step {
        for &a in ORDERS[self.order].1.iter().rev() {
            p = Step::Swap(a, Box::new(p));
        }
        for (a, basis) in self.sections.iter().enumerate().rev() {
            if !basis.is_empty() {
                p = Step::Project(a as u8, pivots(basis).collect(), Box::new(p));
            }
        }
        p
    }

    /// Expand a model back into the raw quotient before lifting its fiber.
    pub(super) fn restore(&self, terms: &mut [Term]) {
        for v in terms {
            for &a in ORDERS[self.order].1.iter().rev() {
                v.swap(a as usize, 2);
            }
            for (x, basis) in v.iter_mut().zip(&self.sections) {
                if !basis.is_empty() {
                    *x = ones(*x).fold(0, |acc, i| acc ^ basis[i]);
                }
            }
        }
    }

    /// The caller has already applied the one-dimensional quotient.
    pub(super) fn project(&self, mut terms: Vec<Term>) -> Vec<Term> {
        for (a, basis) in self.sections.iter().enumerate() {
            if !basis.is_empty() {
                let mask = pivots(basis).fold(0, |mask, x| mask | x);
                for v in &mut terms {
                    v[a] = bitops::extract(v[a] as u64, mask as u64) as u32;
                }
            }
        }
        terms.retain(|v| !v.contains(&0));
        for v in &mut terms {
            *v = ORDERS[self.order].0.map(|a| v[a]);
        }
        terms
    }
}

/// Normalize a quotient without using unrecorded basis changes. The same
/// canonical child can be reached from parents with different transports.
pub(super) fn child(t: &TensorF2, axis: usize, x: u32) -> (TensorF2, Transport) {
    let mut q = t.quotient(axis, x);
    let mut sections: [Vec<u32>; 3] = Default::default();
    for (a, section) in sections.iter_mut().enumerate() {
        let mut basis = q.support(a);
        if basis.is_empty() {
            // The input format requires positive dimensions even at zero.
            basis.push(1);
        }
        if basis.len() == q.dims[a] {
            continue;
        }
        // support() returns a triangular basis ordered by low pivots.
        // Back substitution makes the pivot coordinates an identity matrix.
        for k in (1..basis.len()).rev() {
            let v = basis[k];
            let pivot = 1 << v.trailing_zeros();
            for u in &mut basis[..k] {
                if *u & pivot != 0 {
                    *u ^= v;
                }
            }
        }
        q = q.map(a, &pivots(&basis).collect::<Vec<_>>());
        *section = basis;
    }
    let mut dims = q.dims;
    dims.sort_unstable();
    let mut canonical: Option<TensorF2> = None;
    let mut order = 0;
    for (i, &(perm, _)) in ORDERS.iter().enumerate() {
        if perm.map(|a| q.dims[a]) != dims {
            continue;
        }
        let candidate = q.permute(perm);
        if canonical
            .as_ref()
            .is_none_or(|old| candidate.bits < old.bits)
        {
            canonical = Some(candidate);
            order = i;
        }
    }
    (canonical.unwrap(), Transport { sections, order })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exclusions_precede_contraction_rank_and_blocked_directions_do_not_count_as_cuts() {
        let mut t = TensorF2::zero([3; 3]);
        for i in 0..3 {
            t.add([1 << i; 3]);
        }
        let none = Default::default();
        let mut bans = [vec![1, 3, 5, 5], vec![], vec![]];
        assert_eq!(choose_cover(&t, &none, &none), Some((0, 7)));
        // h=1 leaves only x=7, whereas the maximum rank h=7 leaves
        // three open directions. Duplicate exclusions only count once.
        assert_eq!(choose_cover(&t, &bans, &none), Some((0, 1)));
        bans[0].push(7);
        assert_eq!(choose_cover(&t, &bans, &none), Some((0, 1)));
        let blocked = std::array::from_fn(|_| vec![1, 2, 4]);
        assert_eq!(choose_cover(&t, &none, &blocked), None);
        assert_eq!(choose_cover(&TensorF2::zero([3; 3]), &none, &none), None);
    }

    #[test]
    fn transformed_counts_and_gray_ranks_match_direct_enumeration() {
        for dims in [
            [2, 4, 3],
            [4, 3, 2],
            [3, 2, 4],
            [32, 11, 1],
            [1, 32, 11],
            [11, 1, 32],
        ] {
            let mut t = TensorF2::zero(dims);
            for (i, bits) in t.bits.iter_mut().enumerate() {
                *bits = (i as u32 + 1).wrapping_mul(0x9e3779b9) >> (32 - dims[2]);
            }
            let mut bans: [Vec<u32>; 3] = Default::default();
            let mut blocked: [Vec<u32>; 3] = Default::default();
            for i in 0..4 {
                let mut expected = None;
                for (a, n) in dims.into_iter().enumerate() {
                    if !(2..=11).contains(&n) {
                        continue;
                    }
                    for h in 1..1 << n {
                        let r = rank(t.contraction(a, h));
                        if r == 0 || blocked[a].iter().any(|&x| parity(h, x) != 0) {
                            continue;
                        }
                        let closed = bans[a].iter().filter(|&&x| parity(h, x) != 0).count();
                        let key = ((1usize << (n - 1)) - closed, Reverse(r), a, h);
                        expected = Some(expected.map_or(key, |old| key.min(old)));
                    }
                }
                assert_eq!(
                    choose_cover(&t, &bans, &blocked),
                    expected.map(|(_, _, a, h)| (a, h))
                );
                for (a, n) in dims.into_iter().enumerate() {
                    if (2..=11).contains(&n) && i < n {
                        bans[a].push(1 << i);
                        if i == 1 {
                            blocked[a].push(3);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn one_canonical_child_transports_to_every_axis_order() {
        let mut t = TensorF2::zero([5, 4, 32]);
        for v in [
            [3, 7, 0x80000003],
            [2, 6, 0x80000002],
            [4, 1, 0x80000001],
            [8, 7, 4],
        ] {
            t.add(v);
        }
        let (canonical, _) = child(&t, 0, 16);
        assert_eq!(canonical.ranks(), canonical.dims);
        for (order, _) in ORDERS {
            let t = t.permute(order);
            let axis = order.iter().position(|&i| i == 0).unwrap();
            let q = t.quotient(axis, 16);
            let (c, transport) = child(&t, axis, 16);
            assert_eq!(canonical, c);
            let mut projected = transport.project(q.terms());
            assert!(c.verified(&projected));
            transport.restore(&mut projected);
            assert!(q.verified(&projected));
            let mut terms = c.terms();
            transport.restore(&mut terms);
            assert!(q.verified(&terms));
            sudriter_cert::verify(&q, 1, &transport.proof(Step::Flat(2))).unwrap();
        }
    }

    #[test]
    fn zero_quotient_retains_positive_dimensions() {
        let mut t = TensorF2::zero([3, 32, 5]);
        t.add([3, 1 << 31, 31]);
        let (q, transport) = child(&t, 0, 3);
        assert_eq!(q, TensorF2::zero([1; 3]));
        assert!(transport.project(vec![]).is_empty());
    }
}
