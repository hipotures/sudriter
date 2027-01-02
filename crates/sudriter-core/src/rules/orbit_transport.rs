//! Universal orbit-transport cover reducer (SDT opcode 34).
//!
//! Discovers verified linear symmetries of any binary tensor (including axis
//! permutations), decomposes cover hyperplanes into orbits, refutes only one
//! representative per orbit, and emits an independently verifiable
//! `Step::OrbitTransport` certificate.
use super::*;
use std::collections::{HashMap, HashSet, VecDeque};
use sudriter_cert::{
    image, insert,
    orbit_transport::{Action, MAX_ACTIONS, MAX_AXIS_DIM, MAX_REPS, Rep, Witness, check_action},
};

pub struct OrbitTransport;

const MAX_RECURSION_DEPTH: usize = 2;
const MAX_CANDIDATE_MASKS: usize = 8;

pub(crate) fn units(n: usize) -> Vec<u32> {
    (0..n).map(|i| 1 << i).collect()
}

/// Fit a linear map `rows` on mode `a` such that `src.map(a, &rows) == *dst`.
fn fit_mode(src: &TensorF2, dst: &TensorF2, a: usize) -> Option<Vec<u32>> {
    let n = src.dims[a];
    let mut pivot = std::collections::BTreeMap::new();
    for x in units(n) {
        let mut v = src.contraction(a, x);
        let mut mask = x;
        loop {
            let i = v.iter().position(|&y| y != 0)?;
            let pos = (i, v[i].trailing_zeros());
            let Some((u, add)) = pivot.get(&pos) else {
                pivot.insert(pos, (v, mask));
                break;
            };
            for (p, &q) in v.iter_mut().zip(u) {
                *p ^= q;
            }
            mask ^= add;
        }
    }
    units(n)
        .into_iter()
        .map(|x| {
            let mut v = dst.contraction(a, x);
            let mut mask = 0;
            while let Some(i) = v.iter().position(|&y| y != 0) {
                let (u, add) = pivot.get(&(i, v[i].trailing_zeros()))?;
                for (p, &q) in v.iter_mut().zip(u) {
                    *p ^= q;
                }
                mask ^= add;
            }
            Some(mask)
        })
        .collect()
}

fn push_action(t: &TensorF2, actions: &mut Vec<Action>, action: Action) {
    if actions.len() < MAX_ACTIONS
        && check_action(t, &action).is_ok()
        && !actions.contains(&action)
    {
        actions.push(action);
    }
}

/// Fast deterministic symmetry check (~5-80 us, no `Budget` required) used to
/// unlock symmetric tensors above the `sorted[1] + sorted[2]` probe bound
/// while keeping random tensors skipped.
pub(crate) fn has_fast_symmetry(t: &TensorF2) -> bool {
    // 1. Pure axis permutations in S_3, optionally with a single-mode linear
    //    repair (e.g. transpose on mode C for symmetric MM such as SS4).
    for perm in [
        [1u8, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
        [1, 2, 0],
        [2, 0, 1],
    ] {
        let order = perm.map(usize::from);
        if !(0..3).all(|d| t.dims[order[d]] == t.dims[d]) {
            continue;
        }
        let s = t.permute(order);
        if s == *t {
            return true;
        }
        for partner in 0..3 {
            if let Some(m_p) = fit_mode(&s, t, partner) {
                let mut rows = t.dims.map(units);
                rows[partner] = m_p;
                if check_action(t, &Action { perm, rows }).is_ok() {
                    return true;
                }
            }
        }
    }

    // 2. One elementary composite-mode block shear (i=0, j=1) per factorization.
    for a in 0..3 {
        let n = t.dims[a];
        if !(4..=MAX_AXIS_DIM).contains(&n) {
            continue;
        }
        let b = (a + 1) % 3;
        let c = (a + 2) % 3;
        for m in 2..=n / 2 {
            if n % m != 0 {
                continue;
            }
            let k = n / m;
            for col_major in [false, true] {
                let idx = |r: usize, col: usize| if col_major { col * m + r } else { r * k + col };
                let mut m_a = units(n);
                for l in 0..k {
                    m_a[idx(0, l)] ^= 1 << idx(1, l);
                }
                let s = t.map(a, &m_a);
                for partner in [b, c] {
                    if let Some(m_p) = fit_mode(&s, t, partner) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a.clone();
                        rows[partner] = m_p;
                        if check_action(
                            t,
                            &Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        )
                        .is_ok()
                        {
                            return true;
                        }
                    }
                }
            }
        }
    }

    // 3. First few equal-rank unit transpositions on small modes.
    for a in 0..3 {
        let n = t.dims[a];
        if !(2..=10).contains(&n) {
            continue;
        }
        let ranks: Vec<usize> = (0..n).map(|i| rank(t.contraction(a, 1 << i))).collect();
        let b = (a + 1) % 3;
        let c = (a + 2) % 3;
        let mut tested = 0usize;
        'pairs: for i in 0..n {
            for j in (i + 1)..n {
                if ranks[i] != ranks[j] {
                    continue;
                }
                tested += 1;
                if tested > 4 {
                    break 'pairs;
                }
                let mut m_a = units(n);
                m_a.swap(i, j);
                let s = t.map(a, &m_a);
                for partner in [b, c] {
                    if let Some(m_p) = fit_mode(&s, t, partner) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a.clone();
                        rows[partner] = m_p;
                        if check_action(
                            t,
                            &Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        )
                        .is_ok()
                        {
                            return true;
                        }
                    }
                }
                if t.dims[b] == n {
                    let mut m_b = units(n);
                    m_b.swap(i, j);
                    let s2 = s.map(b, &m_b);
                    if let Some(m_c) = fit_mode(&s2, t, c) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a;
                        rows[b] = m_b;
                        rows[c] = m_c;
                        if check_action(
                            t,
                            &Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        )
                        .is_ok()
                        {
                            return true;
                        }
                    }
                }
            }
        }
    }

    false
}

/// Fast symmetry discovery using only pure axis permutations, composite-mode
/// block shears, and equal-rank coordinate swaps.
pub(crate) fn discover_fast_actions(t: &TensorF2, budget: &Budget) -> Vec<Action> {
    let mut actions = Vec::new();
    extend_fast_actions(t, budget, &mut actions);
    actions
}

fn extend_fast_actions(t: &TensorF2, budget: &Budget, actions: &mut Vec<Action>) {
    // Pure axis permutations (handles symmetric/cubic tensors even if incidence search skipped).
    for perm in [
        [1u8, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
        [1, 2, 0],
        [2, 0, 1],
    ] {
        if budget.expired() || actions.len() >= MAX_ACTIONS {
            break;
        }
        if (0..3).all(|d| t.dims[perm[d] as usize] == t.dims[d]) {
            let rows = t.dims.map(units);
            push_action(t, actions, Action { perm, rows });
        }
    }

    // Elementary block shears on any composite mode dimension n = m * k
    // (generates GL_m(F2) x GL_k(F2) on Kronecker/matrix modes in microseconds).
    for a in 0..3 {
        let n = t.dims[a];
        if n < 4 || n > MAX_AXIS_DIM || budget.expired() || actions.len() >= MAX_ACTIONS {
            continue;
        }
        let b = (a + 1) % 3;
        let c = (a + 2) % 3;
        for m in 2..=n / 2 {
            if n % m != 0 {
                continue;
            }
            let k = n / m;
            for col_major in [false, true] {
                let idx = |r: usize, col: usize| if col_major { col * m + r } else { r * k + col };
                for i in 0..m {
                    for j in 0..m {
                        if i == j || budget.expired() || actions.len() >= MAX_ACTIONS {
                            continue;
                        }
                        let mut m_a = units(n);
                        for l in 0..k {
                            m_a[idx(i, l)] ^= 1 << idx(j, l);
                        }
                        let s = t.map(a, &m_a);
                        for partner in [b, c] {
                            if let Some(m_p) = fit_mode(&s, t, partner) {
                                let mut rows = t.dims.map(units);
                                rows[a] = m_a.clone();
                                rows[partner] = m_p;
                                push_action(
                                    t,
                                    actions,
                                    Action {
                                        perm: [0, 1, 2],
                                        rows,
                                    },
                                );
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // Elementary coordinate transpositions on small modes when contraction ranks match.
    for a in 0..3 {
        let n = t.dims[a];
        if n < 2 || n > 10 || budget.expired() || actions.len() >= MAX_ACTIONS {
            continue;
        }
        let ranks: Vec<usize> = (0..n)
            .map(|i| rank(t.contraction(a, 1 << i)))
            .collect();
        let b = (a + 1) % 3;
        let c = (a + 2) % 3;
        for i in 0..n {
            for j in (i + 1)..n {
                if budget.expired() || actions.len() >= MAX_ACTIONS {
                    break;
                }
                if ranks[i] != ranks[j] {
                    continue;
                }
                let mut m_a = units(n);
                m_a.swap(i, j);
                let s = t.map(a, &m_a);
                // First check if a single partner mode repairs `s` back to `t`.
                let mut found = false;
                for partner in [b, c] {
                    if let Some(m_p) = fit_mode(&s, t, partner) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a.clone();
                        rows[partner] = m_p;
                        push_action(
                            t,
                            actions,
                            Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        );
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                // Check simultaneous coordinate swap on two equal-sized modes (e.g. diagonal tensors).
                if t.dims[b] == n {
                    let mut m_b = units(n);
                    m_b.swap(i, j);
                    let s2 = s.map(b, &m_b);
                    if let Some(m_c) = fit_mode(&s2, t, c) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a;
                        rows[b] = m_b;
                        rows[c] = m_c;
                        push_action(
                            t,
                            actions,
                            Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        );
                    }
                }
            }
        }
    }
}

/// Discover verified symmetries of `t` using contraction-incidence generators
/// plus fast elementary axis permutations, block shears, and coordinate swaps.
pub(crate) fn discover_actions(t: &TensorF2, budget: &Budget) -> Vec<Action> {
    let mut actions = crate::frontier::orbit::symmetries(t, budget);
    extend_fast_actions(t, budget, &mut actions);
    actions
}

/// Compute a linearly independent spanning subset per axis of the orbit of
/// `(start_axis, start_x)` under `actions` (bounded BFS for speed).
pub(crate) fn orbit_span(
    dims: [usize; 3],
    actions: &[Action],
    start_axis: usize,
    start_x: u32,
) -> [Vec<u32>; 3] {
    const MAX_VISITED: usize = 4096;
    let n = dims[start_axis];
    let mut transitions: [Vec<(usize, &[u32])>; 3] = Default::default();
    for action in actions {
        for dst in 0..3 {
            if dims[dst] == n {
                let src = action.perm[dst] as usize;
                transitions[src].push((dst, action.rows[dst].as_slice()));
            }
        }
    }
    let mut pivots = [[0u32; 32]; 3];
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    visited.insert((start_axis, start_x));
    queue.push_back((start_axis, start_x));
    while let Some((cur_a, cur_x)) = queue.pop_front() {
        insert(&mut pivots[cur_a], cur_x);
        if visited.len() >= MAX_VISITED {
            continue;
        }
        for &(dst, rows) in &transitions[cur_a] {
            let next_x = image(rows, cur_x);
            if visited.len() < MAX_VISITED && visited.insert((dst, next_x)) {
                queue.push_back((dst, next_x));
            }
        }
    }
    std::array::from_fn(|a| pivots[a].into_iter().filter(|&v| v != 0).collect())
}

pub(crate) struct OrbitInfo {
    pub rep_axis: u8,
    pub rep_x: u32,
    pub size: usize,
    /// Basis of the linear span of directions in this orbit lying on each axis.
    pub span_basis: [Vec<u32>; 3],
    pub blocked: bool,
    pub excluded_rep: Option<(u8, u32)>,
}

/// Partition all nonzero directions on axes of dimension `n` into orbits under
/// `actions`, optionally marking blocked orbits and selecting already-excluded
/// representatives.
pub(crate) fn decompose_orbits_marked(
    t: &TensorF2,
    n: usize,
    actions: &[Action],
    excluded: &[Vec<u32>; 3],
    blocked: &[Vec<u32>; 3],
    budget: Option<&Budget>,
) -> Option<Vec<OrbitInfo>> {
    let total = 1usize << n;
    let mut visited = [vec![false; total], vec![false; total], vec![false; total]];
    let mut transitions: [Vec<(usize, &[u32])>; 3] = Default::default();
    for action in actions {
        for dst in 0..3 {
            if t.dims[dst] == n {
                let src = action.perm[dst] as usize;
                transitions[src].push((dst, action.rows[dst].as_slice()));
            }
        }
    }
    let excl: [Vec<u32>; 3] = std::array::from_fn(|a| {
        let mut v = excluded[a].clone();
        v.sort_unstable();
        v
    });
    let blk: [Vec<u32>; 3] = std::array::from_fn(|a| {
        let mut v = blocked[a].clone();
        v.sort_unstable();
        v
    });

    let mut orbits = Vec::new();
    let mut queue = VecDeque::new();
    let mut steps = 0usize;
    for start_axis in 0..3 {
        if t.dims[start_axis] != n {
            continue;
        }
        for start_x in 1..total {
            if visited[start_axis][start_x] {
                continue;
            }
            if let Some(b) = budget
                && steps.is_multiple_of(1024)
                && b.expired()
            {
                return None;
            }
            visited[start_axis][start_x] = true;
            queue.push_back((start_axis, start_x as u32));
            let mut rep_axis = start_axis as u8;
            let mut rep_x = start_x as u32;
            let mut size = 0usize;
            let mut pivots = [[0u32; 32]; 3];
            let mut is_blocked = false;
            let mut excluded_rep: Option<(u8, u32)> = None;

            while let Some((cur_a, cur_x)) = queue.pop_front() {
                steps += 1;
                if let Some(b) = budget
                    && steps.is_multiple_of(4096)
                    && b.expired()
                {
                    return None;
                }
                size += 1;
                insert(&mut pivots[cur_a], cur_x);
                if (cur_x.count_ones(), cur_a as u8, cur_x)
                    < (rep_x.count_ones(), rep_axis, rep_x)
                {
                    rep_axis = cur_a as u8;
                    rep_x = cur_x;
                }
                if !is_blocked && blk[cur_a].binary_search(&cur_x).is_ok() {
                    is_blocked = true;
                }
                if excl[cur_a].binary_search(&cur_x).is_ok() {
                    let cand = (cur_a as u8, cur_x);
                    if excluded_rep.is_none_or(|(oa, ox)| {
                        (cur_x.count_ones(), cand.0, cand.1) < (ox.count_ones(), oa, ox)
                    }) {
                        excluded_rep = Some(cand);
                    }
                }
                for &(dst, rows) in &transitions[cur_a] {
                    let next_x = image(rows, cur_x);
                    if !visited[dst][next_x as usize] {
                        visited[dst][next_x as usize] = true;
                        queue.push_back((dst, next_x));
                    }
                }
            }

            let span_basis = std::array::from_fn(|a| {
                pivots[a].into_iter().filter(|&v| v != 0).collect::<Vec<_>>()
            });
            orbits.push(OrbitInfo {
                rep_axis,
                rep_x,
                size,
                span_basis,
                blocked: is_blocked,
                excluded_rep,
            });
        }
    }
    Some(orbits)
}

/// Partition all nonzero directions on axes of dimension `n` into orbits under `actions`.
pub(crate) fn decompose_orbits(t: &TensorF2, n: usize, actions: &[Action]) -> Vec<OrbitInfo> {
    let empty: [Vec<u32>; 3] = Default::default();
    decompose_orbits_marked(t, n, actions, &empty, &empty, None).unwrap()
}

pub(crate) fn nullspace_basis(n: usize, basis: &[u32]) -> Vec<u32> {
    let mut pivots = [0u32; 32];
    for &x in basis {
        insert(&mut pivots, x);
    }
    (0..n)
        .filter(|&i| pivots[i] == 0)
        .map(|i| {
            let mut h = 1u32 << i;
            for j in (0..i).rev() {
                h |= parity(pivots[j], h) << j;
            }
            h
        })
        .collect()
}

/// Select up to `MAX_CANDIDATE_MASKS` nonzero masks `h` on `axis` with nonzero
/// contraction that hit the fewest distinct orbits.
fn candidate_masks(t: &TensorF2, axis: usize, orbits: &[OrbitInfo], budget: &Budget) -> Vec<(u32, Vec<usize>)> {
    let n = t.dims[axis];
    let hit_orbits = |h: u32| -> Vec<usize> {
        orbits
            .iter()
            .enumerate()
            .filter_map(|(oid, o)| {
                o.span_basis[axis]
                    .iter()
                    .any(|&b| parity(h, b) != 0)
                    .then_some(oid)
            })
            .collect()
    };

    let mut raw_masks: Vec<u32> = Vec::new();
    if n <= 10 {
        raw_masks.extend(1..(1u32 << n));
    } else {
        for i in 0..n {
            raw_masks.push(1u32 << i);
        }
        raw_masks.push(((1u64 << n) - 1) as u32);
        for o in orbits {
            if !o.span_basis[axis].is_empty() && o.span_basis[axis].len() < n {
                for h in nullspace_basis(n, &o.span_basis[axis]) {
                    raw_masks.push(h);
                }
            }
        }
        // Also sample pairwise sums of nullspace/unit masks.
        let base_len = raw_masks.len().min(64);
        for i in 0..base_len {
            for j in (i + 1)..base_len {
                let x = raw_masks[i] ^ raw_masks[j];
                if x != 0 {
                    raw_masks.push(x);
                }
            }
        }
        raw_masks.sort_unstable();
        raw_masks.dedup();
    }

    let mut best: Vec<(usize, usize, u32, Vec<usize>)> = Vec::new();
    for h in raw_masks {
        if budget.expired() {
            break;
        }
        let hit = hit_orbits(h);
        if hit.is_empty() || hit.len() > MAX_REPS {
            continue;
        }
        let total_weight: usize = hit.iter().map(|&oid| orbits[oid].size).sum();
        best.push((hit.len(), total_weight, h, hit));
    }
    best.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));

    // Deduplicate by exact orbit-set so we never retry identical representative sets.
    let mut selected = Vec::new();
    let mut seen_sets: Vec<Vec<usize>> = Vec::new();
    for (_, _, h, hit) in best {
        if selected.len() >= MAX_CANDIDATE_MASKS || budget.expired() {
            break;
        }
        if seen_sets.contains(&hit) {
            continue;
        }
        if rank(t.contraction(axis, h)) == 0 {
            continue;
        }
        seen_sets.push(hit.clone());
        selected.push((h, hit));
    }
    selected
}

fn solve_representative(q: &TensorF2, r: usize, depth: usize, b: &Budget) -> Option<Step> {
    if b.expired() {
        return None;
    }
    // 1. Fast local leaves (Concision, SpanCut, 1C, Q4, Labels2A).
    let mut node = NodeState::new(q.clone(), r);
    let mut child_b = b.clone();
    child_b.frontier = true;
    child_b.nodes = b.nodes.min(8192);
    if let Excluded(p) = leaf(&mut node, &child_b) {
        return Some(p);
    }
    // 2. Fast coding & pricing leaves (PairPacking, PuncturedCode, MixedDistancePacking, etc.).
    let mut node = NodeState::new(q.clone(), r);
    if let Excluded(p) = dispatch(&packing::Packing, &mut node, EventMask::ROOT, &child_b) {
        return Some(p);
    }
    for rule in [
        &punctured_code::PuncturedCode as &dyn Rule,
        &mixed_distance_packing::MixedDistancePacking,
        &basis_pricing::BasisPricing,
        &subcode_spectrum::SubcodeSpectrum,
        &higher_rank_pricing::HigherRankPricing,
        &triple_packing::TriplePacking,
        &multi_puncture::MultiPuncture,
        &split_compatibility::SplitCompatibility,
        &weight_distribution::WeightDistribution,
    ] {
        if b.expired() {
            return None;
        }
        let mut node = NodeState::new(q.clone(), r);
        if let Excluded(p) = dispatch(rule, &mut node, EventMask::ROOT, &child_b) {
            return Some(p);
        }
    }
    // 3. Full local solve (including Quotient / RQ / MixedGrid) under a bounded slice.
    let mut slice = child_b.clone();
    slice.until = slice.until.min(Instant::now() + Duration::from_millis(250));
    let mut node = NodeState::new(q.clone(), r);
    if let Excluded(p) = solve_after_scan(&mut node, &slice, true) {
        return Some(p);
    }
    // 4. Optional bounded recursive OrbitTransport on symmetric quotient children.
    if depth + 1 < MAX_RECURSION_DEPTH && r > 1 && !b.expired() {
        return search_with_depth(q, r, depth + 1, b);
    }
    None
}

fn search_with_depth(t: &TensorF2, r: usize, depth: usize, b: &Budget) -> Option<Step> {
    if r == 0 || r >= t.bits.len() || b.expired() {
        return None;
    }
    let actions = discover_actions(t, b);
    if actions.is_empty() {
        return None;
    }

    // Order eligible axes by smallest dimension first.
    let mut axes: Vec<usize> = (0..3)
        .filter(|&a| (2..=MAX_AXIS_DIM).contains(&t.dims[a]))
        .collect();
    axes.sort_by_key(|&a| t.dims[a]);

    let mut orbits_by_dim: HashMap<usize, Vec<OrbitInfo>> = HashMap::new();
    for axis in axes {
        if b.expired() {
            return None;
        }
        let n = t.dims[axis];
        let orbits = orbits_by_dim
            .entry(n)
            .or_insert_with(|| decompose_orbits(t, n, &actions));

        let axis_orbits = orbits
            .iter()
            .filter(|o| !o.span_basis[axis].is_empty())
            .count();
        // Only pursue orbit transport when symmetries strictly compress a cover.
        if axis_orbits >= (1usize << (n - 1)) {
            continue;
        }

        let masks = candidate_masks(t, axis, orbits, b);
        if masks.is_empty() {
            continue;
        }

        let relevant_actions: Vec<Action> = actions
            .iter()
            .filter(|act| {
                (0..3).any(|d| {
                    t.dims[d] == n
                        && (act.perm[d] as usize != d || act.rows[d] != units(n))
                })
            })
            .cloned()
            .collect();
        if relevant_actions.is_empty() {
            continue;
        }

        let mut cache: HashMap<usize, Option<Step>> = HashMap::new();
        for (h, hit) in masks {
            if b.expired() {
                return None;
            }
            if hit.iter().any(|oid| matches!(cache.get(oid), Some(None))) {
                continue;
            }
            let mut order = hit.clone();
            // Refute smaller / simpler representatives first; fail fast on open orbits.
            order.sort_by_key(|&oid| (orbits[oid].rep_x.count_ones(), orbits[oid].size));
            let mut ok = true;
            for oid in order {
                if cache.contains_key(&oid) {
                    continue;
                }
                let o = &orbits[oid];
                let q = t.quotient(o.rep_axis as usize, o.rep_x);
                let proof = solve_representative(&q, r - 1, depth, b);
                let solved = proof.is_some();
                cache.insert(oid, proof);
                if !solved {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let reps = hit
                .iter()
                .map(|&oid| {
                    let o = &orbits[oid];
                    Rep {
                        axis: o.rep_axis,
                        x: o.rep_x,
                        proof: cache[&oid].clone().unwrap(),
                    }
                })
                .collect();
            let step = Step::OrbitTransport(
                axis as u8,
                Box::new(Witness {
                    mask: h,
                    actions: relevant_actions.clone(),
                    reps,
                }),
            );
            if sudriter_cert::verify(t, r, &step).is_ok() {
                return Some(step);
            }
        }
    }
    None
}

impl Rule for OrbitTransport {
    fn id(&self) -> RuleId {
        RuleId::OrbitTransport
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        let mut sorted = s.tensor.dims;
        sorted.sort_unstable();
        app(e.has(EventMask::ROOT)
            && s.cap > 0
            && s.cap < s.tensor.bits.len()
            && (s.cap <= sorted[1] + sorted[2] || has_fast_symmetry(&s.tensor))
            && s.tensor
                .dims
                .iter()
                .any(|&n| (2..=MAX_AXIS_DIM).contains(&n)))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            Applicability::Skip
        } else {
            self.probe(s, e)
        }
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        search_with_depth(s.tensor(), s.cap(), 0, &b).map_or(Open, Excluded)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontier_budget_skips_orbit_transport() {
        let t = generate::mm(2, 2, 2).unwrap();
        let node = NodeState::new(t, 6);
        let mut b = Budget::new(500_000, Duration::from_secs(5));
        assert_eq!(
            OrbitTransport.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        assert_eq!(
            OrbitTransport.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Skip
        );
    }

    #[test]
    fn has_fast_symmetry_detects_symmetric_tensors_and_skips_random() {
        assert!(has_fast_symmetry(&generate::mm(3, 3, 3).unwrap()));
        assert!(has_fast_symmetry(&generate::mm(2, 4, 4).unwrap()));
        assert!(has_fast_symmetry(&generate::mm(4, 4, 4).unwrap()));
        assert!(has_fast_symmetry(&generate::ss(4).unwrap()));
        assert!(has_fast_symmetry(&generate::mm(2, 3, 4).unwrap()));
        assert!(has_fast_symmetry(&generate::mm(2, 3, 5).unwrap()));

        let mut random = TensorF2::zero([10, 10, 16]);
        let mut seed = 0x519048991acea1u64;
        for word in &mut random.bits {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *word = seed as u32 & 0xffff;
        }
        assert!(!has_fast_symmetry(&random));
    }
}
