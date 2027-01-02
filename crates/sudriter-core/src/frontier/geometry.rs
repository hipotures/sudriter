//! Mandatory affine covers and reversible changes of quotient coordinates.
use super::graph;
use crate::*;
use std::{
    cmp::Reverse,
    time::{Duration, Instant},
};

// This only bounds the stack-resident Walsh transform. Larger axes use
// the orthogonal complement of the blocked directions below.
const WALSH_BITS: usize = 11;

// Within a block of 2^(p+1) consecutive integers, p the low set bit of h,
// all higher bits are constant and toggling p toggles parity. Precisely one
// half-block is active. The cursor is u64 so 2^32 is a valid end marker.
fn active_half(block: u64, half: u64, h: u32) -> u64 {
    if parity(block as u32, h) == 1 {
        block
    } else {
        block + half
    }
}

/// First x >= next in the affine cover, in the checker's numeric order.
/// Skip inactive runs in constant time even when h has only its top bit set.
pub(super) fn next_direction(n: usize, h: u32, next: u64) -> Option<u32> {
    let end = 1u64 << n;
    if next >= end || h == 0 {
        return None;
    }
    let half = 1u64 << h.trailing_zeros();
    let block = next & !(2 * half - 1);
    let start = active_half(block, half, h);
    if next < start + half {
        return Some(next.max(start) as u32);
    }
    let block = block + 2 * half;
    (block < end).then(|| active_half(block, half, h) as u32)
}

/// Exact number of required child directions strictly below a saved cursor.
pub(super) fn prefix_count(h: u32, next: u64) -> u64 {
    debug_assert_ne!(h, 0);
    let half = 1u64 << h.trailing_zeros();
    let block = next & !(2 * half - 1);
    block / 2 + next.saturating_sub(active_half(block, half, h)).min(half)
}

// A cover with any witnessed child cannot refute its parent. Valid h for
// a potential refutation therefore belong to the nullspace of the blocked
// rows. If contraction by every basis vector vanishes, linearity rules out
// every h in that nullspace. Also try prefix sums to favor larger ranks.
fn wide_masks(n: usize, blocked: &[u32]) -> impl Iterator<Item = u32> {
    let mut pivots = [0; 32];
    for &x in blocked {
        sudriter_cert::insert(&mut pivots, x);
    }
    let mut sum = 0;
    (0..n).filter(move |&i| pivots[i] == 0).flat_map(move |i| {
        let mut h = 1u32 << i;
        for j in (0..i).rev() {
            h |= parity(pivots[j], h) << j;
        }
        sum ^= h;
        std::iter::once(h).chain((h != sum).then_some(sum))
    })
}

// A non-concise axis can run out of nonzero contractions even before
// the feasible directions span the whole coordinate space.
pub(super) fn blocked(t: &TensorF2, axis: usize, directions: &[u32]) -> bool {
    wide_masks(t.dims[axis], directions)
        .all(|h| t.contraction(axis, h).into_iter().all(|row| row == 0))
}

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

/// A quotient has rank at most the product of its two shortest axes.
/// At similar cover costs, avoid trivial children. Balance the short
/// axes only within two cuts of the five-generator range. Outside that
/// window the extra directions can exhaust the graph before the first
/// children have a chance to close.
/// These estimates are used only for ordering. Actual support ranks may
/// decrease further after taking a quotient.
fn shape_order(
    mut dims: [usize; 3],
    axis: usize,
    cap: usize,
    balance: bool,
) -> (bool, bool, usize, Reverse<usize>) {
    let wide = dims[axis] > WALSH_BITS;
    dims[axis] -= 1;
    dims.sort_unstable();
    let [a, b, c] = dims;
    let trivial = cap > a * b;
    // On wide axes retain the cheapest available branching factor.
    if balance && !wide {
        (wide, trivial, cap.saturating_sub(c + 1), Reverse(a * b))
    } else {
        (wide, trivial, 0, Reverse(0))
    }
}

/// Within a class prefer the fewest open directions and then higher
/// contraction rank. Keep proven exclusions ahead of shape heuristics.
pub(super) fn choose_cover(
    t: &TensorF2,
    cap: usize,
    excluded: &[Vec<u32>; 3],
    blocked: &[Vec<u32>; 3],
) -> Option<(usize, u32)> {
    let mut dims = t.dims;
    dims.sort_unstable();
    let [a, b, c] = dims;
    let gap = cap.saturating_sub(c);
    let uncut = excluded.iter().all(Vec::is_empty);
    let balance = uncut && (6..=7).contains(&gap) && b <= a + 1;
    let avoid_trivial = uncut && b <= a + 2;
    let mut best = (
        (true, true, usize::MAX, Reverse(0)),
        usize::MAX,
        Reverse(0),
        0,
        0,
    );
    let mut costs = [0i32; 1 << WALSH_BITS];
    for (a, n) in t.dims.into_iter().enumerate() {
        if n < 2 {
            continue;
        }
        let shape = shape_order(t.dims, a, if avoid_trivial { cap } else { 0 }, balance);
        let width = 1usize << (n - 1);
        let least = width.saturating_sub(excluded[a].len());
        let height = t.dims[usize::from(a == 0)];
        let max_rank = height.min(t.dims[if a == 2 { 1 } else { 2 }]);
        if (shape, least, Reverse(max_rank), a) >= (best.0, best.1, best.2, best.3) {
            continue;
        }
        if n > WALSH_BITS {
            // Only the priority estimate depends on exclusions. Completion
            // always requires distinct, proved edges for the whole cover.
            for h in wide_masks(n, &blocked[a]) {
                let cuts = excluded[a].iter().filter(|&&x| parity(h, x) == 1).count();
                let open = width.saturating_sub(cuts);
                if (shape, open, Reverse(max_rank), a, h as usize) >= best {
                    continue;
                }
                let r = rank(t.contraction(a, h));
                if r > 0 {
                    best = best.min((shape, open, Reverse(r), a, h as usize));
                }
            }
            continue;
        }
        let size = 2 * width;
        adjustments(&mut costs[..size], &excluded[a], &blocked[a]);

        // Walk all contractions in Gray order. Build the unit slices once,
        // then update a single matrix on the stack without allocating.
        let mut units = [[0u32; 32]; WALSH_BITS];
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
            if open > width || (shape, open, Reverse(max_rank), a, h) >= best {
                continue;
            }
            let r = rank(rows[..height].iter().copied());
            if r != 0 {
                best = best.min((shape, open, Reverse(r), a, h));
            }
        }
    }
    (best.4 != 0).then_some((best.3, best.4 as u32))
}

#[derive(Clone, Debug)]
pub(super) struct OrbitPlan {
    pub axis: usize,
    pub h: u32,
    pub actions: Vec<sudriter_cert::orbit_transport::Action>,
    pub reps: Vec<(u8, u32)>,
}

#[derive(Clone, Debug)]
pub(super) enum CoverChoice {
    Plain(usize, u32),
    Orbit(OrbitPlan),
}

const DESCENDANT_MAX_ORBIT_DIM: usize = 12;

fn has_repeated_unit_ranks(t: &TensorF2, max_dim: usize) -> bool {
    use sudriter_cert::orbit_transport::MAX_AXIS_DIM;
    t.dims.into_iter().enumerate().any(|(a, n)| {
        if !(4..=max_dim).contains(&n) {
            return false;
        }
        let mut seen = [0usize; MAX_AXIS_DIM];
        let mut count = 0usize;
        for i in 0..n {
            let r = rank(t.contraction(a, 1 << i));
            if !seen[..count].contains(&r) {
                seen[count] = r;
                count += 1;
            }
        }
        count <= n / 2
    })
}

fn orbit_candidate_masks(
    t: &TensorF2,
    axis: usize,
    orbits: &[rules::orbit_transport::OrbitInfo],
    eff_blocked: &[u32],
    b: &Budget,
) -> Vec<u32> {
    let n = t.dims[axis];
    let ns = rules::orbit_transport::nullspace_basis(n, eff_blocked);
    if ns.is_empty() {
        return Vec::new();
    }
    let mut masks = Vec::new();
    if ns.len() <= 10 {
        let total = 1usize << ns.len();
        for bits in 1..total {
            let mut h = 0u32;
            let mut m = bits;
            while m != 0 {
                let i = m.trailing_zeros() as usize;
                h ^= ns[i];
                m &= m - 1;
            }
            masks.push(h);
        }
    } else {
        masks.extend(ns.iter().copied());
        let all = ns.iter().copied().fold(0u32, |acc, x| acc ^ x);
        if all != 0 {
            masks.push(all);
        }
        let base_len = ns.len().min(32);
        for i in 0..base_len {
            for j in (i + 1)..base_len {
                masks.push(ns[i] ^ ns[j]);
            }
        }
        for o in orbits {
            if b.expired() || masks.len() >= 512 {
                break;
            }
            if !o.blocked && !o.span_basis[axis].is_empty() && o.span_basis[axis].len() < n {
                let mut combined = eff_blocked.to_vec();
                combined.extend_from_slice(&o.span_basis[axis]);
                for h in rules::orbit_transport::nullspace_basis(n, &combined) {
                    if h != 0 {
                        masks.push(h);
                    }
                }
            }
        }
        masks.sort_unstable();
        masks.dedup();
    }
    masks
}

pub(super) fn choose_cover_or_orbit(
    t: &TensorF2,
    cap: usize,
    depth: usize,
    excluded: &[Vec<u32>; 3],
    blocked: &[Vec<u32>; 3],
    b: &Budget,
) -> Option<CoverChoice> {
    use rules::orbit_transport::{
        OrbitInfo, decompose_orbits_marked, discover_actions, discover_fast_actions, units,
    };
    use std::collections::HashMap;
    use sudriter_cert::orbit_transport::{Action, MAX_AXIS_DIM, MAX_BYTES, MAX_REPS, meta_bytes};

    let max_orbit_dim = if depth == 0 {
        MAX_AXIS_DIM
    } else {
        DESCENDANT_MAX_ORBIT_DIM
    };
    let (plain_axis, plain_h) = choose_cover(t, cap, excluded, blocked)?;
    let raw_width = 1usize
        .checked_shl((t.dims[plain_axis] - 1) as u32)
        .unwrap_or(usize::MAX);
    let plain = CoverChoice::Plain(plain_axis, plain_h);
    if raw_width < 8 || b.expired() || !t.dims.iter().any(|&n| (4..=max_orbit_dim).contains(&n)) {
        return Some(plain);
    }

    let orbit_limit = if depth == 0 {
        Duration::from_millis(10)
    } else {
        Duration::from_micros(500)
    };
    let mut orbit_b = b.clone();
    orbit_b.until = orbit_b.until.min(Instant::now() + orbit_limit);
    if orbit_b.expired() {
        return Some(plain);
    }

    let repeated = has_repeated_unit_ranks(t, max_orbit_dim);
    if (depth > 4 && !repeated) || orbit_b.expired() {
        return Some(plain);
    }

    let fast_limit = if depth == 0 {
        Duration::from_millis(5)
    } else {
        Duration::from_micros(250)
    };
    let mut fast_b = orbit_b.clone();
    fast_b.until = fast_b.until.min(Instant::now() + fast_limit);
    let mut actions = discover_fast_actions(t, &fast_b);
    if actions.is_empty() && (depth == 0 || (depth <= 2 && raw_width <= 512)) && !orbit_b.expired()
    {
        actions = discover_actions(t, &orbit_b);
    }
    if actions.is_empty() || orbit_b.expired() {
        return Some(plain);
    }

    let mut dims = t.dims;
    dims.sort_unstable();
    let [d0, d1, d2] = dims;
    let gap = cap.saturating_sub(d2);
    let uncut = excluded.iter().all(Vec::is_empty);
    let balance = uncut && (6..=7).contains(&gap) && d1 <= d0 + 1;
    let avoid_trivial = uncut && d1 <= d0 + 2;

    let raw_open = raw_width.saturating_sub(
        excluded[plain_axis]
            .iter()
            .filter(|&&x| parity(plain_h, x) == 1)
            .count(),
    );

    let mut orbits_by_dim: HashMap<usize, Vec<OrbitInfo>> = HashMap::new();
    let mut best: Option<(
        (bool, bool, usize, Reverse<usize>),
        usize,
        usize,
        Reverse<usize>,
        usize,
        u32,
        Vec<(u8, u32)>,
    )> = None;

    let mut axes = [0usize, 1, 2];
    axes.sort_by_key(|&a| t.dims[a]);
    for axis in axes {
        let n = t.dims[axis];
        if !(3..=max_orbit_dim).contains(&n) || orbit_b.expired() {
            continue;
        }
        if !orbits_by_dim.contains_key(&n) {
            let Some(orbits) =
                decompose_orbits_marked(t, n, &actions, excluded, blocked, Some(&orbit_b))
            else {
                break;
            };
            orbits_by_dim.insert(n, orbits);
        }
        let orbits = &orbits_by_dim[&n];
        let mut eff_blocked = Vec::new();
        let mut blocked_pivots = [0u32; 32];
        for o in orbits {
            if o.blocked {
                for &v in &o.span_basis[axis] {
                    if sudriter_cert::insert(&mut blocked_pivots, v) {
                        eff_blocked.push(v);
                    }
                }
            }
        }
        if super::geometry::blocked(t, axis, &eff_blocked) {
            continue;
        }
        let axis_orbits = orbits
            .iter()
            .filter(|o| !o.blocked && !o.span_basis[axis].is_empty())
            .count();
        let axis_width = 1usize << (n - 1);
        if axis_orbits >= axis_width && (depth >= 1 || raw_width <= super::graph::MAX_COVER_CHILDREN)
        {
            continue;
        }
        let shape = shape_order(t.dims, axis, if avoid_trivial { cap } else { 0 }, balance);
        let masks = orbit_candidate_masks(t, axis, orbits, &eff_blocked, &orbit_b);
        for h in masks {
            if orbit_b.expired() {
                break;
            }
            let mut hit_orbits = Vec::new();
            let mut hit_blocked = false;
            let mut open_orbits = 0usize;
            for (oid, o) in orbits.iter().enumerate() {
                if o.span_basis[axis].iter().any(|&v| parity(h, v) != 0) {
                    if o.blocked {
                        hit_blocked = true;
                        break;
                    }
                    hit_orbits.push(oid);
                    if o.excluded_rep.is_none() {
                        open_orbits += 1;
                    }
                    if hit_orbits.len() > MAX_REPS {
                        break;
                    }
                }
            }
            if hit_blocked || hit_orbits.is_empty() || hit_orbits.len() > MAX_REPS {
                continue;
            }
            let total_reps = hit_orbits.len();
            if let Some(ref cur) = best
                && (shape, open_orbits, total_reps) > (cur.0, cur.1, cur.2)
            {
                continue;
            }
            let r = rank(t.contraction(axis, h));
            if r == 0 {
                continue;
            }
            let cand_key = (shape, open_orbits, total_reps, Reverse(r), axis, h);
            if let Some(ref cur) = best
                && cand_key >= (cur.0, cur.1, cur.2, cur.3, cur.4, cur.5)
            {
                continue;
            }
            let mut reps: Vec<(u8, u32)> = hit_orbits
                .into_iter()
                .map(|oid| {
                    let o = &orbits[oid];
                    o.excluded_rep.unwrap_or((o.rep_axis, o.rep_x))
                })
                .collect();
            reps.sort_unstable_by_key(|&(ra, rx)| (rx.count_ones(), ra, rx));
            best = Some((shape, open_orbits, total_reps, Reverse(r), axis, h, reps));
        }
    }

    let Some((_, open_orbits, total_reps, _, axis, h, reps)) = best else {
        return Some(plain);
    };
    let n = t.dims[axis];
    let unit_n = units(n);
    let relevant_actions: Vec<Action> = actions
        .into_iter()
        .filter(|act| {
            (0..3).any(|d| t.dims[d] == n && (act.perm[d] as usize != d || act.rows[d] != unit_n))
        })
        .collect();
    if relevant_actions.is_empty() || meta_bytes(&relevant_actions, &reps) > MAX_BYTES {
        return Some(plain);
    }

    let accept = if depth == 0 {
        raw_width > super::graph::MAX_COVER_CHILDREN
            || (total_reps < raw_width
                && open_orbits < raw_open
                && (total_reps * 4 <= raw_width * 3 || raw_width - total_reps >= 4))
    } else {
        total_reps <= super::graph::MAX_COVER_CHILDREN
            && total_reps * 2 <= raw_width
            && open_orbits < raw_open
    };
    if accept {
        Some(CoverChoice::Orbit(OrbitPlan {
            axis,
            h,
            actions: relevant_actions,
            reps,
        }))
    } else {
        Some(plain)
    }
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

    /// Outermost opcode of proof(), without expanding the child. Even a
    /// single swap hides any projection at the start of the local recipe.
    pub(super) fn leading_projection(
        &self,
        inner: Option<rules::Projection>,
    ) -> Option<rules::Projection> {
        for (axis, basis) in self.sections.iter().enumerate() {
            if !basis.is_empty() {
                return Some((axis as u8, pivots(basis).collect()));
            }
        }
        if self.order == 0 { inner } else { None }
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
pub(super) fn normalize(mut q: TensorF2) -> (TensorF2, Transport) {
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

pub(super) fn child(t: &TensorF2, axis: usize, x: u32) -> (TensorF2, Transport) {
    normalize(t.quotient(axis, x))
}

pub(super) fn branch_child(t: &TensorF2, key: &graph::BranchKey) -> (TensorF2, Transport) {
    match key {
        graph::BranchKey::Subspace { axis, basis, .. } => {
            let a = *axis as usize;
            let qmap = sudriter_cert::subspace_conflict::subspace_quotient_map(t.dims[a], basis);
            normalize(t.map(a, &qmap))
        }
    }
}

/// Choose a subspace split plan (`Mode B` block-rank tree, or `Mode A` bounded
/// dual when all 1D axes are blocked). Returns `None` when no compact valid
/// plan exists within the tight budget.
#[allow(clippy::too_many_arguments)]
pub(super) fn choose_subspace_split(
    t: &TensorF2,
    cap: usize,
    depth: usize,
    no_1d_cover: bool,
    feasible: &[Vec<u32>; 3],
    blocked_branches: &[graph::BranchKey],
    refuted_branches: &[graph::BranchKey],
    b: &Budget,
) -> Option<graph::SubspaceSplitState> {
    use rules::subspace_conflict::{
        MAX_MODE_A_DIM, MAX_MODE_B_DIM, can_close_mode_b_optimistic, candidate_block_maps,
        decompose_subspace_orbits, filter_relevant_actions, span_nonzero,
    };
    use std::collections::HashSet;
    use sudriter_cert::{
        inverse_triple::oriented,
        subspace_conflict::{MAX_BYTES, MAX_REPS, RepMeta, meta_bytes_len},
    };

    if cap < 2 || cap >= t.bits.len() || b.expired() {
        return None;
    }
    if !t.dims.iter().any(|&n| (3..=MAX_MODE_B_DIM).contains(&n)) {
        return None;
    }

    let limit = if depth == 0 {
        Duration::from_millis(25)
    } else {
        Duration::from_millis(5)
    };
    let mut sb = b.clone();
    sb.until = sb.until.min(Instant::now() + limit);
    if sb.expired() {
        return None;
    }

    let fast_limit = if depth == 0 {
        Duration::from_millis(10)
    } else {
        Duration::from_millis(2)
    };
    let mut fast_b = sb.clone();
    fast_b.until = fast_b.until.min(Instant::now() + fast_limit);
    let mut actions = rules::orbit_transport::discover_fast_actions(t, &fast_b);
    if actions.is_empty() && (no_1d_cover || depth <= 2) && !sb.expired() {
        actions = rules::orbit_transport::discover_actions(t, &sb);
    }

    let feasible_1d: [HashSet<u32>; 3] =
        std::array::from_fn(|a| feasible[a].iter().copied().collect());
    let blocked_set: HashSet<&graph::BranchKey> = blocked_branches.iter().collect();
    let refuted_set: HashSet<&graph::BranchKey> = refuted_branches.iter().collect();
    let max_orbits = if no_1d_cover { MAX_REPS.min(64) } else { 8 };

    // Pass 1: Mode B (HighCostTree) over candidate factor / Koszul block maps.
    let mut axes: Vec<usize> = (0..3)
        .filter(|&a| {
            let n = t.dims[a];
            (4..=MAX_MODE_A_DIM).contains(&n) || ((7..=MAX_MODE_B_DIM).contains(&n) && !actions.is_empty())
        })
        .collect();
    axes.sort_by_key(|&a| t.dims[a]);

    for axis in axes {
        if sb.expired() {
            return None;
        }
        let n = t.dims[axis];
        let ot = oriented(t, axis);
        let block_maps = candidate_block_maps(&ot, cap);
        if block_maps.is_empty() {
            continue;
        }
        let rel_actions = filter_relevant_actions(t, n, &actions);
        let v_len = 1usize << n;
        let kd_options: &[(usize, u8)] = if (4..=6).contains(&n) {
            &[(1, 1), (2, 2), (1, 2)]
        } else {
            &[(1, 1), (1, 2)]
        };

        for (_f, phi, exc) in block_maps {
            if sb.expired() {
                return None;
            }
            let in_h: Vec<bool> = (0..v_len).map(|x| exc[x] > 0).collect();

            for &(k, delta) in kd_options {
                if sb.expired() || cap <= usize::from(delta) {
                    continue;
                }
                let Some(orbits) =
                    decompose_subspace_orbits(t, n, k, axis, &rel_actions, &|| sb.expired())
                else {
                    continue;
                };
                if orbits.is_empty() || orbits.len() > max_orbits {
                    continue;
                }

                // Filter out orbits already known feasible and rank by H_phi coverage.
                let mut scored: Vec<(bool, usize, usize, usize, graph::BranchKey, RepMeta)> =
                    Vec::new();
                for orb in &orbits {
                    if k == 1 && delta == 1 {
                        // Every vector in a 1D orbit is equivalent under `rel_actions`.
                        // Skip the entire orbit if any member is a verified feasible 1D direction.
                        let any_feasible = orb.members_on_axis.iter().any(|b| {
                            b.first()
                                .is_some_and(|v| feasible_1d[axis].contains(v))
                        }) || (orb.rep_basis.len() == 1
                            && feasible_1d[orb.rep_axis as usize].contains(&orb.rep_basis[0]));
                        if any_feasible {
                            continue;
                        }
                    }
                    let key = graph::BranchKey::Subspace {
                        axis: orb.rep_axis,
                        basis: orb.rep_basis.clone(),
                        delta,
                    };
                    if blocked_set.contains(&key) {
                        continue;
                    }
                    let mut pair_hits = 0usize;
                    let mut hit_set = HashSet::new();
                    for basis in &orb.members_on_axis {
                        let sp = span_nonzero(basis);
                        let cnt = sp.iter().filter(|&&x| in_h[x]).count();
                        if cnt >= 2 {
                            pair_hits += cnt * (cnt - 1) / 2;
                        }
                        for x in sp {
                            if in_h[x] {
                                hit_set.insert(x);
                            }
                        }
                    }
                    if hit_set.is_empty() {
                        continue;
                    }
                    let is_refuted = refuted_set.contains(&key);
                    let meta = RepMeta {
                        rep_axis: orb.rep_axis,
                        basis: orb.rep_basis.clone(),
                        cap: (cap - usize::from(delta)) as u16,
                    };
                    scored.push((
                        is_refuted,
                        pair_hits,
                        hit_set.len(),
                        orb.members_on_axis.len(),
                        key,
                        meta,
                    ));
                }
                if scored.is_empty() {
                    continue;
                }
                // Check optimistic closure using ALL non-feasible orbits for this (phi, k, delta).
                let cand_metas: Vec<RepMeta> = scored.iter().map(|x| x.5.clone()).collect();
                if !can_close_mode_b_optimistic(t, cap, axis, &rel_actions, &phi, &cand_metas) {
                    continue;
                }
                // Admit already-refuted reps first, then highest-impact orbits.
                scored.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then(b.1.cmp(&a.1))
                        .then(b.2.cmp(&a.2))
                        .then(b.3.cmp(&a.3))
                        .then(a.4.cmp(&b.4))
                });
                let candidates: Vec<graph::BranchKey> =
                    scored.into_iter().map(|x| x.4).collect();
                if meta_bytes_len(&rel_actions, &cand_metas, 0) <= MAX_BYTES {
                    return Some(graph::SubspaceSplitState {
                        axis: axis as u8,
                        actions: rel_actions,
                        phi: Some(graph::BlockMapWire::from_cert(&phi)),
                        candidates,
                        next: 0,
                    });
                }
            }
        }
    }

    // Pass 2: Mode A (BoundedDual) fallback ONLY when all 1D axes are blocked.
    if !no_1d_cover || sb.expired() {
        return None;
    }
    let mut axes_a: Vec<usize> = (0..3)
        .filter(|&a| (3..=MAX_MODE_A_DIM).contains(&t.dims[a]))
        .collect();
    axes_a.sort_by_key(|&a| t.dims[a]);
    for axis in axes_a {
        if sb.expired() {
            return None;
        }
        let n = t.dims[axis];
        if n > 5 && actions.is_empty() {
            continue;
        }
        let rel_actions = filter_relevant_actions(t, n, &actions);
        let Some(orbits) = decompose_subspace_orbits(t, n, 1, axis, &rel_actions, &|| sb.expired())
        else {
            continue;
        };
        if orbits.is_empty() || orbits.len() > MAX_REPS || (n == 6 && orbits.len() > 16) {
            continue;
        }
        let mut candidates = Vec::with_capacity(orbits.len());
        let mut metas = Vec::with_capacity(orbits.len());
        let mut any_new = false;
        for orb in &orbits {
            let feasible_d1 = orb
                .members_on_axis
                .iter()
                .any(|b| b.first().is_some_and(|v| feasible_1d[axis].contains(v)))
                || (orb.rep_basis.len() == 1
                    && feasible_1d[orb.rep_axis as usize].contains(&orb.rep_basis[0]));
            let mut picked = None;
            for delta in [1u8, 2u8] {
                if cap <= usize::from(delta) {
                    continue;
                }
                if delta == 1 && feasible_d1 {
                    continue;
                }
                let key = graph::BranchKey::Subspace {
                    axis: orb.rep_axis,
                    basis: orb.rep_basis.clone(),
                    delta,
                };
                if !blocked_set.contains(&key) {
                    picked = Some(key);
                    break;
                }
            }
            let Some(key) = picked else {
                continue;
            };
            if !refuted_set.contains(&key) {
                any_new = true;
            }
            metas.push(RepMeta {
                rep_axis: orb.rep_axis,
                basis: orb.rep_basis.clone(),
                cap: (cap - usize::from(match key {
                    graph::BranchKey::Subspace { delta, .. } => delta,
                })) as u16,
            });
            candidates.push(key);
        }
        if !candidates.is_empty()
            && (any_new || candidates.iter().all(|k| refuted_set.contains(k)))
            && meta_bytes_len(&rel_actions, &metas, 0) <= MAX_BYTES
        {
            candidates.sort_by_key(|k| !refuted_set.contains(k));
            return Some(graph::SubspaceSplitState {
                axis: axis as u8,
                actions: rel_actions,
                phi: None,
                candidates,
                next: 0,
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affine_cursor_matches_checker_and_skips_empty_high_bit_runs() {
        for n in 2..=8 {
            for h in 1..1u32 << n {
                let expected = directions(n, h);
                for next in 1..=1u64 << n {
                    let pos = expected.partition_point(|&x| u64::from(x) < next);
                    assert_eq!(prefix_count(h, next), pos as u64);
                    assert_eq!(next_direction(n, h, next), expected.get(pos).copied());
                }
            }
        }
        let high = 1u32 << 31;
        let end = 1u64 << 32;
        assert_eq!(next_direction(32, high, 1), Some(high));
        assert_eq!(prefix_count(high, high as u64), 0);
        assert_eq!(next_direction(32, high, end - 1), Some(u32::MAX));
        assert_eq!(next_direction(32, high, end), None);
        assert_eq!(prefix_count(high, end), end / 2);
        assert_eq!(next_direction(32, high | 1, end - 1), None);
        assert_eq!(prefix_count(high | 1, end), end / 2);
    }

    #[test]
    fn wide_cover_exists_for_identity_and_off_diagonal_slices() {
        // The narrow-axis cutoff previously skipped every axis of this tensor.
        let mut t = TensorF2::zero([12; 3]);
        for i in 0..12 {
            t.add([1, 1 << i, 1 << i]);
            if i > 0 {
                t.add([1 << i, 1, 1 << i]);
            }
        }
        let none = Default::default();
        let (axis, h) = choose_cover(&t, 0, &none, &none).unwrap();
        assert_ne!(rank(t.contraction(axis, h)), 0);
        let x = next_direction(12, h, 1).unwrap();
        assert_eq!(parity(x, h), 1);
        let (q, transport) = child(&t, axis, x);
        let raw = t.quotient(axis, x);
        let mut model = transport.project(raw.terms());
        assert!(q.verified(&model));
        transport.restore(&mut model);
        assert!(raw.verified(&model));
    }

    #[test]
    fn wide_cover_finds_a_nonunit_mask_orthogonal_to_blocked_directions() {
        for n in [16, 32] {
            let high = 1u32 << (n - 1);
            let mut t = TensorF2::zero([10, 10, n]);
            t.add([1, 1, high]);
            let mut blocked: [Vec<u32>; 3] =
                t.dims.map(|size| (0..size).map(|i| 1u32 << i).collect());
            blocked[2].retain(|&x| x != high && x != 1);
            blocked[2].push(high | 1);
            let none = Default::default();
            assert_eq!(choose_cover(&t, 0, &none, &blocked), Some((2, high | 1)));
            blocked[2].push(high);
            assert_eq!(choose_cover(&t, 0, &none, &blocked), None);
        }
    }

    #[test]
    fn exclusions_precede_contraction_rank_and_blocked_directions_do_not_count_as_cuts() {
        let mut t = TensorF2::zero([3; 3]);
        for i in 0..3 {
            t.add([1 << i; 3]);
        }
        let none = Default::default();
        let mut bans = [vec![1, 3, 5, 5], vec![], vec![]];
        assert_eq!(choose_cover(&t, 0, &none, &none), Some((0, 7)));
        // h=1 leaves only x=7, whereas the maximum rank h=7 leaves
        // three open directions. Duplicate exclusions only count once.
        assert_eq!(choose_cover(&t, 0, &bans, &none), Some((0, 1)));
        bans[0].push(7);
        assert_eq!(choose_cover(&t, 0, &bans, &none), Some((0, 1)));
        let blocked = std::array::from_fn(|_| vec![1, 2, 4]);
        assert_eq!(choose_cover(&t, 0, &none, &blocked), None);
        assert_eq!(choose_cover(&TensorF2::zero([3; 3]), 0, &none, &none), None);
    }

    #[test]
    fn large_gap_balances_short_axes_and_respects_cuts_and_witnesses() {
        let mut t = TensorF2::zero([6, 7, 9]);
        for i in 0..9 {
            t.add([1 << (i % 6), 1 << (i % 7), 1 << i]);
        }
        let none = Default::default();
        // A cut on the middle axis keeps 6 * 6 coordinates, one more
        // than cutting the short axis. Cutting the long axis keeps the gap.
        let (axis, h) = choose_cover(&t, 16, &none, &none).unwrap();
        assert_eq!(axis, 1);
        assert!(rank(t.contraction(axis, h)) > 0);
        let bans = [vec![1], vec![], vec![]];
        assert_eq!(choose_cover(&t, 16, &bans, &none).unwrap().0, 0);
        let blocked = [vec![], (0..7).map(|i| 1 << i).collect(), vec![]];
        assert_eq!(choose_cover(&t, 16, &none, &blocked).unwrap().0, 0);
    }

    #[test]
    fn avoid_a_cover_with_a_coordinate_model_for_every_child() {
        let mut t = TensorF2::zero([3, 5, 7]);
        for i in 0..7 {
            t.add([1 << (i % 3), 1 << (i % 5), 1 << i]);
        }
        let none = Default::default();
        // At child cap 10 every 2 by 5 by 7 tensor fits trivially.
        assert_eq!(choose_cover(&t, 11, &none, &none).unwrap().0, 1);
        assert_eq!(choose_cover(&t, 10, &none, &none).unwrap().0, 0);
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
                    choose_cover(&t, 0, &bans, &blocked),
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
