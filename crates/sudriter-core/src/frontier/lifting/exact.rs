//! Exact completion of a *fixed* quotient decomposition with at most one
//! extra product. Other decompositions of this quotient are unconstrained.
use super::{Budget, Edge, TensorF2, Term, ones, valid};
use sudriter_cert::{insert, parity};

#[derive(Debug, PartialEq, Eq)]
pub enum OneSlot {
    Model(Vec<Term>),
    /// A projected two-by-two minor has rank two throughout this fiber.
    Minor,
    /// No choice of the extra product solves the linear equations.
    Infeasible,
    /// Invalid input, exhausted work allowance, or cooperative cancellation.
    Incomplete,
}

/// A direction is the short factor of the missing outer product. For each
/// nonzero direction, solve for the long factor, including zero. The node
/// allowance limits how many such systems may be tried.
pub fn one_slot(t: &TensorF2, axis: usize, x: u32, w: &[Term], budget: &Budget) -> OneSlot {
    if budget.nodes == 0
        || budget.expired()
        || axis >= 3
        || t.validate().is_err()
        || t.dims[axis] < 2
        || !valid(x, t.dims[axis])
        || !t.quotient(axis, x).verified(w)
    {
        return OneSlot::Incomplete;
    }
    let edge = Edge::new(t, axis, x, w, w.len() + 1);
    solve(&edge, &t.contraction(axis, edge.pivot), budget)
}

#[inline]
fn combine(rows: &[u32], mask: u32) -> u32 {
    ones(mask).fold(0, |v, i| v ^ rows[i])
}

struct Projection {
    mask: usize,
    image: u32,
    span: [u32; 32],
}

// For two row masks p,q, kill the long factors c_i whenever either mask
// sees b_i. If pM,qM are independent modulo that span, two dual columns
// send them to the identity and kill every variable product. This checks
// the minor without guessing the dual columns. A miss is inconclusive.
fn minor(rows: &[u32], cols: usize, products: &[[u32; 2]], budget: &Budget) -> Option<bool> {
    // Bound the quadratic prefilter's working set. Prefer independent rows
    // of M so a high pivot is visible even on matrices wider than the cache.
    // The following linear solver still uses *all* matrix entries.
    const MAX_MASKS: usize = 1 << 10;
    let end = (1u64 << rows.len()).min(MAX_MASKS as u64) as usize;
    let mut basis = [0; 32];
    let mut priority = 0u32;
    for (i, &v) in rows.iter().enumerate() {
        if insert(&mut basis, v) {
            priority |= 1 << i;
        }
    }
    let mut masks = [0u32; MAX_MASKS];
    for (bit, i) in ones(priority)
        .chain(ones(!priority))
        .take(end.ilog2() as usize)
        .enumerate()
    {
        masks[1 << bit] = 1 << i;
    }
    let mut eligible = [false; MAX_MASKS];
    let mut probes: Vec<Projection> = Vec::new();
    'probe: for p in 1..end {
        if budget.expired() {
            return None;
        }
        let low = p & p.wrapping_neg();
        masks[p] = masks[p ^ low] ^ masks[low];
        let image = combine(rows, masks[p]);
        if image == 0 {
            continue;
        }
        let mut span = [0; 32];
        let mut rank = 0;
        for &[b, c] in products {
            if parity(masks[p], b) != 0 && insert(&mut span, c) {
                rank += 1;
                if rank + 2 > cols {
                    continue 'probe;
                }
            }
        }
        let mut extended = span;
        if !insert(&mut extended, image) {
            continue;
        }
        eligible[p] = true;
        'pair: for q in &probes {
            // Every pair spanning this plane kills the same columns.
            // Test it once, after all three masks have passed the filter.
            let third = p ^ q.mask;
            if third >= q.mask || !eligible[third] {
                continue;
            }
            let mut joined = span;
            let mut size = rank;
            for &word in &q.span[..cols] {
                if word != 0 && insert(&mut joined, word) {
                    size += 1;
                    if size + 2 > cols {
                        continue 'pair;
                    }
                }
            }
            if insert(&mut joined, image) && insert(&mut joined, q.image) {
                return Some(true);
            }
        }
        probes.push(Projection {
            mask: p,
            image,
            span,
        });
    }
    Some(false)
}

// A linear combination of the original matrix-entry equations. Store its
// coefficient matrix D and the constant D:M. A product (b,c) contributes
// (b^T D)c. This representation has no word-size limit on the term count.
struct Form {
    rows: [u32; 32],
    rhs: u32,
}
impl Form {
    #[inline]
    fn evaluate(&self, [b, c]: [u32; 2]) -> u32 {
        parity(combine(&self.rows, b), c)
    }
}

// Solve the remaining equations (u^T D)v = D:M with 32 coefficient bits
// and one augmented bit. Set all free variables to zero.
fn long_factor(forms: &[Form], u: u32) -> Option<u32> {
    let mut pivots = [0u64; 32];
    for f in forms {
        let mut eq = u64::from(combine(&f.rows, u)) | (u64::from(f.rhs) << 32);
        while eq != 0 {
            let i = eq.trailing_zeros() as usize;
            if i == 32 {
                return None;
            }
            if pivots[i] == 0 {
                pivots[i] = eq;
                break;
            }
            eq ^= pivots[i];
        }
    }
    let mut v = 0;
    for (i, eq) in pivots.into_iter().enumerate().rev() {
        let bit = parity(eq as u32, v) ^ (eq >> 32) as u32;
        v |= bit << i;
    }
    Some(v)
}

pub(super) fn solve(edge: &Edge<'_>, base: &[u32], budget: &Budget) -> OneSlot {
    let (mut short, mut long) = (edge.row, edge.col);
    let t = edge.parent;
    let mut transposed = [0; 32];
    let rows = if t.dims[short] > t.dims[long] {
        std::mem::swap(&mut short, &mut long);
        for (i, &v) in base.iter().enumerate() {
            for j in ones(v) {
                transposed[j] |= 1 << i;
            }
        }
        &transposed[..t.dims[short]]
    } else {
        base
    };
    let n = rows.len();
    let m = t.dims[long];
    let products: Vec<_> = edge.terms.iter().map(|w| [w[short], w[long]]).collect();
    if n > 1 && super::capped_rank(rows, 2) >= 2 {
        match minor(rows, m, &products, budget) {
            Some(true) => return OneSlot::Minor,
            Some(false) => (),
            None => return OneSlot::Incomplete,
        }
    }

    // Eliminate all fiber variables once. The stored pivots are triangular
    // in the original terms, and the remaining forms annihilate their span.
    let mut forms = Vec::with_capacity(n * m);
    for (i, &row) in rows.iter().enumerate() {
        for j in 0..m {
            let mut f = Form {
                rows: [0; 32],
                rhs: (row >> j) & 1,
            };
            f.rows[i] = 1 << j;
            forms.push(f);
        }
    }
    let mut pivots = Vec::with_capacity(products.len().min(forms.len()));
    for (i, &p) in products.iter().enumerate() {
        if budget.expired() {
            return OneSlot::Incomplete;
        }
        let Some(k) = forms.iter().position(|f| f.evaluate(p) != 0) else {
            continue;
        };
        let pivot = forms.swap_remove(k);
        for f in &mut forms {
            if f.evaluate(p) != 0 {
                for (a, &b) in f.rows[..n].iter_mut().zip(&pivot.rows) {
                    *a ^= b;
                }
                f.rhs ^= pivot.rhs;
            }
        }
        pivots.push((i, pivot));
    }

    let directions = (1u64 << n) - 1;
    for u in 1..=directions.min(budget.nodes as u64) {
        if budget.expired() {
            return OneSlot::Incomplete;
        }
        let u = u as u32;
        let Some(v) = long_factor(&forms, u) else {
            continue;
        };
        let mut model = edge.section();
        let mut selected = Vec::new();
        for (i, f) in pivots.iter().rev() {
            let mut bit = f.rhs ^ f.evaluate([u, v]);
            for &term in &selected {
                bit ^= f.evaluate(term);
            }
            if bit != 0 {
                model[*i][edge.axis] ^= edge.x;
                selected.push(products[*i]);
            }
        }
        if v != 0 {
            let mut product = [0; 3];
            product[edge.axis] = edge.x;
            product[short] = u;
            product[long] = v;
            model.push(product);
        }
        return if !budget.expired() && model.len() <= edge.cap && t.verified(&model) {
            OneSlot::Model(model)
        } else {
            OneSlot::Incomplete
        };
    }
    if directions > budget.nodes as u64 || budget.expired() {
        OneSlot::Incomplete
    } else {
        OneSlot::Infeasible
    }
}

#[cfg(test)]
mod tests {
    use super::super::{FiberDecision, lift_chunk, lift_gray};
    use super::*;
    use std::{sync::atomic::Ordering, time::Duration};

    fn budget(nodes: usize) -> Budget {
        Budget::new(nodes, Duration::from_secs(30))
    }

    fn two_terms(extra: bool) -> (TensorF2, Vec<Term>) {
        let mut t = TensorF2::zero([2, 2, 32]);
        let w = vec![[1, 1, 2], [1, 2, 4]];
        t.add([3, 1, 2]);
        t.add([3, 2, 4]);
        if extra {
            // Both rows must retain the high bit, so the only possible
            // short factor is 11 and both fiber bits have to change.
            t.add([1, 3, 1 << 31]);
        }
        (t, w)
    }

    #[test]
    fn exact_completion_handles_axis_permutation_and_a_zero_long_factor() {
        for extra in [false, true] {
            let (t, w) = two_terms(extra);
            for order in [
                [0, 1, 2],
                [1, 0, 2],
                [1, 2, 0],
                [0, 2, 1],
                [2, 0, 1],
                [2, 1, 0],
            ] {
                let t = t.permute(order);
                let w: Vec<_> = w.iter().map(|p| order.map(|i| p[i])).collect();
                let axis = order.iter().position(|&i| i == 0).unwrap();
                let OneSlot::Model(model) = one_slot(&t, axis, 1, &w, &budget(3)) else {
                    panic!("expected an exact lift")
                };
                assert_eq!(model.len(), w.len() + usize::from(extra));
                assert!(t.verified(&model));
                let chunk = lift_chunk(&t, axis, 1, &w, 3, 0, &budget(4));
                assert_eq!(chunk.model, Some(model));
                assert_eq!(chunk.residual, usize::from(extra));
                assert_eq!(chunk.one_slot, Some(FiberDecision::Model));
                assert_eq!(chunk.next, None);
            }
        }
    }

    #[test]
    fn high_coordinate_minor_and_dependent_products_beyond_one_word() {
        let mut t = TensorF2::zero([2, 17, 32]);
        t.add([1, 1 << 16, 1 << 31]);
        t.add([1, 1 << 13, 1 << 25]);
        t.add([2, 1 << 4, 1 << 6]);
        assert_eq!(
            one_slot(&t, 0, 1, &[[1, 1 << 4, 1 << 6]], &budget(1)),
            OneSlot::Minor
        );

        let (t, mut w) = two_terms(true);
        w.splice(0..0, std::iter::repeat_n([1, 1, 2], 64));
        let OneSlot::Model(model) = one_slot(&t, 0, 1, &w, &budget(3)) else {
            panic!("dependent columns must preserve feasibility");
        };
        assert!(t.verified(&model));
    }

    #[test]
    fn cancellation_and_partial_search_never_decide_a_fiber() {
        let (t, mut w) = two_terms(true);
        assert_eq!(one_slot(&t, 0, 1, &w, &budget(2)), OneSlot::Incomplete);
        let b = budget(4);
        b.stop.store(true, Ordering::Release);
        assert_eq!(one_slot(&t, 0, 1, &w, &b), OneSlot::Incomplete);
        let result = lift_chunk(&t, 0, 1, &w, 3, 0, &b);
        assert_eq!(result.one_slot, None);
        assert_eq!(result.next, Some(0));
        let result = lift_chunk(&t, 0, 1, &w, 3, 0, &budget(1));
        assert_eq!(result.one_slot, None);
        assert_eq!(result.next, Some(1));
        let hit = lift_chunk(&t, 0, 1, &w, 3, 1, &budget(4));
        assert!(t.verified(&hit.model.unwrap()));
        w[0][1] = 0;
        assert_eq!(one_slot(&t, 0, 1, &w, &budget(4)), OneSlot::Incomplete);
    }

    #[test]
    fn unipotent_family_has_no_lift_and_no_constant_full_minor() {
        // I + a E_12 has rank two for both choices of a. A projected
        // rank-two minor would require killing the nonzero E_12 with
        // invertible row and column maps, so elimination must decide it.
        let mut t = TensorF2::zero([2, 2, 2]);
        t.add([1, 1, 1]);
        t.add([1, 2, 2]);
        t.add([2, 1, 2]);
        let w = [[1, 1, 2]];
        assert_eq!(one_slot(&t, 0, 1, &w, &budget(3)), OneSlot::Infeasible);
        let result = lift_chunk(&t, 0, 1, &w, 2, 0, &budget(4));
        assert_eq!(result.one_slot, Some(FiberDecision::Infeasible));
        assert!(result.next.is_none() && result.model.is_none());
    }

    #[test]
    fn small_fibers_agree_with_full_gray_search() {
        let w = [[1, 1, 3], [1, 2, 4], [1, 3, 6], [1, 4, 5]];
        let b = budget(16);
        for mask in 0..512 {
            let mut t = TensorF2::zero([2, 3, 3]);
            for &[_, y, z] in &w {
                t.add([2, y, z]);
            }
            for i in 0..3 {
                t.add([1, 1 << i, (mask >> (3 * i)) & 7]);
            }
            let oracle = lift_gray(&t, 0, 1, &w, 5, 0, &b);
            match one_slot(&t, 0, 1, &w, &b) {
                OneSlot::Model(model) => {
                    assert!(oracle.model.is_some());
                    assert!(t.verified(&model) && model.len() <= 5);
                }
                OneSlot::Minor | OneSlot::Infeasible => assert!(oracle.model.is_none()),
                OneSlot::Incomplete => panic!("a complete budget covers every direction"),
            }
        }
    }

    #[test]
    fn archived_repeated_direction_has_a_projected_minor() {
        use sudriter_cert::{image, quotient_map};
        let t = crate::generate::ss(4).unwrap();
        let original: Vec<Term> = serde_json::from_str(include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/ss4-model.json"
        )))
        .unwrap();
        assert_eq!(original.len(), 32);
        assert!(t.verified(&original));
        let x = 108;
        // Recompute the published obstruction independently of the search
        // for a minor. The two rows below use little-endian column masks.
        let mut projected = [0u32; 2];
        for &[a, b, c] in &original {
            let left = image(&[538, 396], b);
            let right = image(&[63806, 8704], c);
            if a == x {
                for i in ones(left) {
                    projected[i] ^= right;
                }
            } else {
                assert!(left == 0 || right == 0);
            }
        }
        assert_eq!(projected, [0b11, 0b01]);
        let map = quotient_map(t.dims[0], x);
        let w: Vec<_> = original
            .into_iter()
            .filter_map(|[a, b, c]| {
                let projected = image(&map, a);
                (projected != 0).then_some([projected, b, c])
            })
            .collect();
        assert_eq!(w.len(), 30);
        assert!(t.quotient(0, x).verified(&w));
        let b = budget(1024);
        assert_eq!(one_slot(&t, 0, x, &w, &b), OneSlot::Minor);
        let result = lift_chunk(&t, 0, x, &w, 31, 0, &b);
        assert_eq!(result.one_slot, Some(FiberDecision::Minor));
        assert!(result.next.is_none() && result.model.is_none());
    }
}
