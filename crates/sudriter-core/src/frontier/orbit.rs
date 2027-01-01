//! Construct quotient witnesses by transporting a checked root decomposition.
//! Each witness blocks its direction for a cover refutation. It gives no
//! exclusion and need not lift to a decomposition at the parent cap.

use crate::{Budget, TensorF2, Term, generate, ones};
use sudriter_cert::{image, insert, quotient_map};

/// Upper-triangle coordinates in the same order as generate::ss.
fn entry(n: usize, i: usize, j: usize) -> u32 {
    let (a, b) = (i.min(j), i.max(j));
    1 << (a * n + b - a * (a + 1) / 2)
}

/// Pull a linear functional back through A -> P A P^T, P = I + E_ij.
/// On the diagonal, the two copies of A_ij cancel over F2.
fn pull(n: usize, i: usize, j: usize, x: u32) -> u32 {
    let mut y = x;
    for k in 0..n {
        if x & entry(n, i, k) != 0 {
            y ^= entry(n, j, if k == i { j } else { k });
        }
    }
    y
}

// Elementary additions generate GL(n,2). All these generators are
// involutions, so a depth-first traversal needs only one mutable model.
#[derive(Clone, Copy)]
enum Generator {
    Add(usize, usize),
    Swap,
}

impl Generator {
    fn factor(self, n: usize, axis: usize, x: u32) -> (usize, u32) {
        match self {
            Self::Swap if axis < 2 => (1 - axis, x),
            Self::Swap => (2, ones(x).fold(0, |v, k| v | 1 << (k % n * n + k / n))),
            Self::Add(i, j) if axis == 0 => (0, pull(n, i, j, x)),
            Self::Add(i, j) if axis == 1 => (1, pull(n, j, i, x)),
            Self::Add(i, j) => {
                // P^-1 C P. First add row j to i, then column i to j.
                let row = (1u32 << n) - 1;
                let column = ((1u32 << (n * n)) - 1) / row;
                let y = x ^ (((x >> (j * n)) & row) << (i * n));
                (2, y ^ (((y >> i) & column) << j))
            }
        }
    }

    fn transport(self, n: usize, terms: &mut [Term]) {
        // (P A P^T)(P^-T B P^-1) = P(AB)P^-1 and BA = (AB)^T.
        for term in terms {
            let previous = *term;
            for (axis, x) in previous.into_iter().enumerate() {
                let (a, y) = self.factor(n, axis, x);
                term[a] = y;
            }
        }
    }
}

struct Frame {
    axis: usize,
    x: u32,
    next: usize,
}

impl Frame {
    fn project(&self, t: &TensorF2, model: &[Term], cap: usize) -> Option<Vec<Term>> {
        if !t.verified(model) {
            return None;
        }
        let a = self.axis;
        let rows = quotient_map(t.dims[a], self.x);
        let mut projected = Vec::with_capacity(model.len().min(cap - 1));
        for mut term in model.iter().copied() {
            term[a] = image(&rows, term[a]);
            if term[a] != 0 {
                projected.push(term);
            }
        }
        (projected.len() < cap && t.map(a, &rows).verified(&projected)).then_some(projected)
    }
}

pub(super) fn symmetric_order(t: &TensorF2) -> Option<usize> {
    let n = t.dims[2].isqrt();
    (n >= 2 && n * n == t.dims[2] && generate::ss(n).ok().as_ref() == Some(t)).then_some(n)
}

/// Seed canonical symmetric products using the full input orbits and an
/// independent spanning subset of the output orbits. Each emitted witness
/// is in raw quotient coordinates and has at most cap - 1 terms.
/// A false callback or cancellation stops the traversal immediately.
pub fn feasible_orbit(
    t: &TensorF2,
    cap: usize,
    seed: &[Term],
    budget: &Budget,
    mut emit: impl FnMut(usize, u32, Vec<Term>) -> bool,
) {
    if cap == 0 || budget.expired() || t.validate().is_err() {
        return;
    }
    let Some(n) = symmetric_order(t) else {
        return;
    };
    if !t.verified(seed) {
        return;
    }
    let mut generators = vec![Generator::Swap];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                generators.push(Generator::Add(i, j));
            }
        }
    }
    // Narrow symmetric inputs have at most 15 coordinates. The output
    // orbit can be much larger, so close its span under the generators.
    // Images of dependent directions are in the span of the basis images.
    // The same hyperplanes are blocked by this basis.
    let mut inputs = [vec![false; 1 << t.dims[0]], vec![false; 1 << t.dims[1]]];
    let mut output = [0; 32];
    let mut discover = |axis: usize, x: u32| {
        if axis == 2 {
            insert(&mut output, x)
        } else {
            !std::mem::replace(&mut inputs[axis][x as usize], true)
        }
    };
    let mut stack = Vec::new();
    let mut model = seed.to_vec();
    for axis in 0..3 {
        if budget.expired() {
            return;
        }
        let mut factors: Vec<_> = seed.iter().map(|term| term[axis]).collect();
        factors.sort_unstable();
        for group in factors.chunk_by(|x, y| x == y) {
            let x = group[0];
            // Quotienting kills exactly the occurrences of x.
            if seed.len() - group.len() >= cap || !discover(axis, x) {
                continue;
            }
            model.copy_from_slice(seed);
            stack.push(Frame { axis, x, next: 0 });
            while let Some(frame) = stack.last_mut() {
                if budget.expired() {
                    return;
                }
                if frame.next == 0 {
                    let Some(projected) = frame.project(t, &model, cap) else {
                        return;
                    };
                    if budget.expired() || !emit(frame.axis, frame.x, projected) {
                        return;
                    }
                }
                if let Some(&g) = generators.get(frame.next) {
                    frame.next += 1;
                    let (axis, x) = g.factor(n, frame.axis, frame.x);
                    if discover(axis, x) {
                        g.transport(n, &mut model);
                        stack.push(Frame { axis, x, next: 0 });
                    }
                } else {
                    stack.pop();
                    if let Some(parent) = stack.last() {
                        generators[parent.next - 1].transport(n, &mut model);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parity, rank};
    use std::{collections::BTreeSet, time::Duration};

    fn seed() -> Vec<Term> {
        serde_json::from_str(include_str!("../../../../tests/ss4-model.json")).unwrap()
    }

    fn budget() -> Budget {
        Budget::new(usize::MAX, Duration::from_secs(30))
    }

    #[test]
    fn saved_model_blocks_every_input_hyperplane() {
        let t = generate::ss(4).unwrap();
        let mut directions: [BTreeSet<u32>; 2] = Default::default();
        feasible_orbit(&t, 31, &seed(), &budget(), |a, x, w| {
            assert!(directions[a].insert(x));
            assert_eq!(w.len(), 30);
            assert!(t.quotient(a, x).verified(&w));
            true
        });
        assert_eq!(directions[0], directions[1]);
        let xs = &directions[0];
        assert_eq!(xs.len(), 105);
        assert_eq!(rank(xs.iter().copied()), t.dims[0]);
        let intersect = |h| xs.iter().filter(|&&x| parity(h, x) != 0).count();
        assert_eq!(intersect(40), 60);
        assert_eq!((1..1 << t.dims[0]).map(intersect).min(), Some(28));
    }

    #[test]
    fn generic_transports_preserve_every_entry_and_undo_themselves() {
        for n in 2..=5 {
            let t = generate::ss(n).unwrap();
            let original = t.terms();
            let mut model = original.clone();
            for i in 0..n {
                for j in 0..n {
                    let g = if i == j {
                        Generator::Swap
                    } else {
                        Generator::Add(i, j)
                    };
                    g.transport(n, &mut model);
                    assert!(t.verified(&model));
                    g.transport(n, &mut model);
                    assert_eq!(model, original);
                }
            }
        }
    }

    #[test]
    fn dependent_output_directions_need_only_a_spanning_set() {
        let t = generate::ss(2).unwrap();
        let terms = t.terms();
        let mut outputs = vec![];
        feasible_orbit(&t, terms.len() - 1, &terms, &budget(), |a, x, w| {
            assert!(t.quotient(a, x).verified(&w));
            if a == 2 {
                outputs.push(x);
            }
            true
        });
        // The two off-diagonal matrix units generate the trace-zero space.
        assert_eq!(outputs.len(), 3);
        assert_eq!(rank(outputs), 3);
    }

    #[test]
    fn reject_lookalikes_bad_models_and_insufficient_drops_and_honor_cancellation() {
        let t = generate::ss(4).unwrap();
        let mut seed = seed();
        let mut altered = t.clone();
        altered.add([1; 3]);
        let fail = |_, _, _| -> bool { panic!("unexpected quotient") };
        feasible_orbit(&t, 30, &seed, &budget(), fail);
        feasible_orbit(&t, 31, &seed, &Budget::new(0, Duration::ZERO), fail);
        let mut count = 0;
        feasible_orbit(&t, 31, &seed, &budget(), |_, _, _| {
            count += 1;
            false
        });
        assert_eq!(count, 1);
        seed.push([1; 3]);
        assert!(altered.verified(&seed));
        feasible_orbit(&t, 32, &seed, &budget(), fail);
        feasible_orbit(&altered, 32, &seed, &budget(), fail);
    }
}
