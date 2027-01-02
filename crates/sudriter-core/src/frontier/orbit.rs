//! A verified quotient model blocks a cover but need not lift at its parent.
//! Infer candidate linear symmetries from contraction spaces, then check the
//! action on every tensor entry. Missing a symmetry only costs a search hint.

use crate::{Budget, TensorF2, Term, ones, rank};
use sudriter_cert::{image, insert, quotient_map};

/// Fit a linear map to a spanning set of (input, output) pairs. Return
/// the images of the coordinate vectors, rejecting inconsistent pairs.
fn fit(n: usize, pairs: impl IntoIterator<Item = (u32, u32)>) -> Option<Vec<u32>> {
    let mut pivots = [(0, 0); 32];
    for (mut x, mut y) in pairs {
        loop {
            if x == 0 {
                if y != 0 {
                    return None;
                }
                break;
            }
            let p = &mut pivots[x.trailing_zeros() as usize];
            if p.0 == 0 {
                *p = (x, y);
                break;
            }
            x ^= p.0;
            y ^= p.1;
        }
    }
    let mut columns = vec![0; n];
    for i in (0..n).rev() {
        let (x, y) = pivots[i];
        if x == 0 {
            return None;
        }
        columns[i] = ones(x & (x - 1)).fold(y, |acc, j| acc ^ columns[j]);
    }
    Some(columns)
}

fn units(n: usize) -> Vec<u32> {
    (0..n).map(|i| 1 << i).collect()
}

#[derive(PartialEq)]
struct Generator {
    to: [usize; 3],
    rows: [Vec<u32>; 3],
}

impl Generator {
    fn factor(&self, axis: usize, x: u32) -> (usize, u32) {
        (self.to[axis], image(&self.rows[axis], x))
    }

    fn transport(&self, terms: &mut [Term]) {
        for term in terms {
            for (axis, x) in (*term).into_iter().enumerate() {
                let (a, y) = self.factor(axis, x);
                term[a] = y;
            }
        }
    }

    // The DFS uses each generator as its own inverse. Check this on bases
    // and independently verify the full transformed multiplication table.
    fn valid(&self, t: &TensorF2) -> bool {
        for (axis, &n) in t.dims.iter().enumerate() {
            for x in units(n) {
                let (a, y) = self.factor(axis, x);
                if self.factor(a, y) != (axis, x) {
                    return false;
                }
            }
        }
        let mut terms = t.terms();
        self.transport(&mut terms);
        t.verified(&terms)
    }
}

struct Point {
    mask: u32,
    space: Vec<u32>,
}

// Infer involutions on contraction labels. Independent low-rank row spaces
// give anchors. If a pair spans exactly one further low-rank space, that
// third point must follow the pair under any automorphism of the incidence
// structure. Substitute one anchor by a third point and propagate through
// all pairs to determine a candidate linear map on the original labels.
fn candidates(t: &TensorF2, a: usize, budget: &Budget) -> Vec<Vec<u32>> {
    // Limit discovery work, never the number of coordinates verified.
    const PROBES: usize = 2048;
    const POINTS: usize = 64;
    let n = t.dims[a];
    let mut result = vec![units(n)];
    let mut points = Vec::new();
    let mut best = usize::MAX;
    let end = (1u64 << n).min(PROBES as u64);
    for mask in units(n)
        .into_iter()
        .chain((1..end as u32).filter(|x| !x.is_power_of_two()))
    {
        if budget.expired() {
            return result;
        }
        let mut basis = [0; 32];
        let r = t
            .contraction(a, mask)
            .into_iter()
            .filter(|&x| insert(&mut basis, x))
            .count();
        if r == 0 || r > best || 2 * r > t.dims[2] {
            continue;
        }
        if r < best {
            points.clear();
            best = r;
        }
        if points.len() < POINTS {
            points.push(Point {
                mask,
                space: basis.into_iter().filter(|&x| x != 0).collect(),
            });
        }
    }
    if rank(points.iter().map(|p| p.mask)) < n {
        return result;
    }
    let mut span = [0; 32];
    let mut anchors = Vec::new();
    for (i, p) in points.iter().enumerate() {
        let mut next = span;
        if p.space.iter().all(|&x| insert(&mut next, x)) {
            anchors.push(i);
            span = next;
        }
    }
    if anchors.len() == n {
        // The labels already form a basis. Adjacent exchanges generate
        // all permutations when they extend to tensor automorphisms.
        for pair in anchors.windows(2) {
            if let Some(rows) = fit(
                n,
                anchors.iter().map(|&i| {
                    let j = if i == pair[0] {
                        pair[1]
                    } else if i == pair[1] {
                        pair[0]
                    } else {
                        i
                    };
                    (points[i].mask, points[j].mask)
                }),
            ) {
                result.push(rows);
            }
        }
        return result;
    }
    if anchors.len() * (anchors.len() + 1) / 2 < n {
        return result;
    }
    let mut joins = vec![vec![None; points.len()]; points.len()];
    for (i, p) in points.iter().enumerate() {
        if budget.expired() {
            return result;
        }
        for (j, q) in points[..i].iter().enumerate() {
            let mut span = [0; 32];
            if !p
                .space
                .iter()
                .chain(&q.space)
                .all(|&x| insert(&mut span, x))
            {
                continue;
            }
            let mut third = points.iter().enumerate().filter(|(k, r)| {
                let mut tmp = span;
                *k != i && *k != j && r.space.iter().all(|&x| !insert(&mut tmp, x))
            });
            if let Some((k, _)) = third.next()
                && third.next().is_none()
            {
                joins[i][j] = Some(k);
                joins[j][i] = Some(k);
            }
        }
    }
    let labels = |base: &[usize]| {
        let mut labels: Vec<_> = base.iter().map(|&i| points[i].mask).collect();
        for (k, &i) in base.iter().enumerate() {
            for &j in &base[..k] {
                labels.push(joins[i][j].map_or(0, |p| points[p].mask));
            }
        }
        labels
    };
    let before = labels(&anchors);
    for (k, &i) in anchors.iter().enumerate() {
        // The two contraction bases may have been chosen independently.
        // Allow a third point from any incident line, even when its other
        // endpoint is not itself a selected anchor.
        for &replacement in joins[i].iter().flatten() {
            if anchors.contains(&replacement) {
                continue;
            }
            let mut after = anchors.clone();
            after[k] = replacement;
            // A map on contraction labels acts by its transpose on terms.
            if let Some(rows) = fit(n, before.iter().copied().zip(labels(&after)))
                && rank(rows.iter().copied()) == n
            {
                result.push(rows);
            }
        }
    }
    result
}

fn generators(t: &TensorF2, budget: &Budget) -> Vec<Generator> {
    let mut result = Vec::new();
    for c in 0..3 {
        let [a, b] = [(c + 1) % 3, (c + 2) % 3];
        let u = t.permute([a, b, c]);
        let [m, n, d] = u.dims;
        let mut try_pair = |v: &TensorF2, left: &[u32], right: &[u32], swap: bool| {
            // Complete the action on the third mode by linearity.
            let Some(columns) = fit(d, v.bits.iter().copied().zip(u.bits.iter().copied())) else {
                return;
            };
            let mut rows: [Vec<u32>; 3] = Default::default();
            rows[a] = left.to_vec();
            rows[b] = right.to_vec();
            rows[c] = units(d).into_iter().map(|x| image(&columns, x)).collect();
            let mut to = [0, 1, 2];
            if swap {
                to.swap(a, b);
            }
            let g = Generator { to, rows };
            if g.valid(t) && !result.contains(&g) {
                result.push(g);
            }
        };
        if m == n {
            try_pair(&u.permute([1, 0, 2]), &units(m), &units(n), true);
        }
        let rights = candidates(&u, 1, budget);
        for (i, left) in candidates(&u, 0, budget).iter().enumerate() {
            if budget.expired() {
                return result;
            }
            let v = u.map(0, left);
            for (j, right) in rights.iter().enumerate() {
                if i + j != 0 {
                    try_pair(&v.map(1, right), left, right, false);
                }
            }
        }
    }
    result
}

/// Convert discovered tensor automorphisms into certified `OrbitTransport`
/// actions. Every returned action is independently checked by `check_action`.
pub(crate) fn symmetries(
    t: &TensorF2,
    budget: &Budget,
) -> Vec<sudriter_cert::orbit_transport::Action> {
    use sudriter_cert::orbit_transport::{Action, MAX_ACTIONS, check_action};
    let mut actions = Vec::new();
    for g in generators(t, budget) {
        if actions.len() >= MAX_ACTIONS || budget.expired() {
            break;
        }
        // Each `Generator` is an involution sending (axis, x) -> (g.to[axis], image(g.rows[axis], x)).
        // Since `g.to` is an involution, `perm[dst] = g.to[dst]` maps source axis `perm[dst]` to `dst`.
        let mut perm = [0u8; 3];
        let mut rows: [Vec<u32>; 3] = Default::default();
        for src in 0..3 {
            let dst = g.to[src];
            perm[dst] = src as u8;
            rows[dst] = g.rows[src].clone();
        }
        let action = Action { perm, rows };
        if check_action(t, &action).is_ok() && !actions.contains(&action) {
            actions.push(action);
        }
    }
    actions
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

/// Project verified seeds on each eligible direction. Follow all discovered
/// symmetries, even if they exchange modes. The identity works on every tensor.
/// Each callback receives a verified witness in raw quotient coordinates.
pub fn feasible_orbit(
    t: &TensorF2,
    cap: usize,
    seed: &[Term],
    budget: &Budget,
    emit: impl FnMut(usize, u32, Vec<Term>) -> bool,
) {
    Actions::default().visit(t, cap, seed, budget, emit)
}

// All models audited at a given parent use exactly the same tensor.
// Share its verified symmetry generators for this one audit only.
#[derive(Default)]
pub(super) struct Actions(std::cell::OnceCell<Vec<Generator>>);

impl Actions {
    pub(super) fn prepare(t: &TensorF2, budget: &Budget) -> Self {
        Self(generators(t, budget).into())
    }

    pub(super) fn visit(
        &self,
        t: &TensorF2,
        cap: usize,
        seed: &[Term],
        budget: &Budget,
        mut emit: impl FnMut(usize, u32, Vec<Term>) -> bool,
    ) {
        if cap == 0 || budget.expired() || t.validate().is_err() || !t.verified(seed) {
            return;
        }
        // Bound the DFS on large orbits by retaining a spanning subset. Images
        // of dependent directions lie in the span of the basis images. This
        // blocks exactly the same hyperplanes as the entire orbit.
        let mut basis = [[0; 32]; 3];
        let mut seen: [std::collections::HashSet<u32>; 3] = Default::default();
        let mut discover = |axis: usize, x: u32| {
            let independent = insert(&mut basis[axis], x);
            let widest = t.dims.iter().filter(|&&d| d >= t.dims[axis]).count() == 1;
            if widest || seen[axis].len() >= 1024 {
                independent
            } else {
                seen[axis].insert(x)
            }
        };
        let mut stack = Vec::new();
        let mut model = seed.to_vec();
        for axis in 0..3 {
            if t.dims[axis] < 2 {
                continue;
            }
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
                    let generators = self.0.get_or_init(|| generators(t, budget));
                    if let Some(g) = generators.get(frame.next) {
                        frame.next += 1;
                        let (axis, x) = g.factor(frame.axis, frame.x);
                        if discover(axis, x) {
                            g.transport(&mut model);
                            stack.push(Frame { axis, x, next: 0 });
                        }
                    } else {
                        stack.pop();
                        if let Some(parent) = stack.last() {
                            generators[parent.next - 1].transport(&mut model);
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{generate, parity, rank};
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
            let actions = generators(&t, &budget());
            assert!(!actions.is_empty());
            for g in actions {
                g.transport(&mut model);
                assert!(t.verified(&model));
                g.transport(&mut model);
                assert_eq!(model, original);
            }
        }
    }

    #[test]
    fn arbitrary_axes_and_noncanonical_bases() {
        let t = generate::ss(3).unwrap();
        let (t, _, _) = generate::dense(t, 57).unwrap();
        let t = t.permute([2, 0, 1]);
        let actions = generators(&t, &budget());
        assert!(actions.len() > 1);
        for g in actions {
            assert!(g.valid(&t));
        }
    }

    #[test]
    fn generic_coordinate_permutations_and_direct_projections() {
        let mut t = TensorF2::zero([3; 3]);
        for x in units(3) {
            t.add([x, x, x]);
        }
        let mut seed = t.terms();
        // Keep two extra copies of a direction so only its quotient
        // immediately fits the child cap. The others require transport.
        seed.extend([[1, 1, 1]; 2]);
        let mut masks = [0; 3];
        feasible_orbit(&t, 3, &seed, &budget(), |a, x, w| {
            assert_eq!(w.len(), 2);
            assert!(t.quotient(a, x).verified(&w));
            masks[a] |= x;
            true
        });
        assert_eq!(masks, [7; 3]);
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
    fn verify_altered_inputs_and_reject_bad_models_or_insufficient_drops() {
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
        let mut direct = false;
        feasible_orbit(&altered, 32, &seed, &budget(), |a, x, w| {
            assert!(altered.quotient(a, x).verified(&w));
            direct |= a == 0 && x == 108;
            true
        });
        assert!(direct);
    }
}
