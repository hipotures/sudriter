//! Universal `SubspaceConflict` producer (SDT v2 opcode 36).
//!
//! Zero tensor-family hardcoding. Discovers verified symmetries via
//! `orbit_transport::discover_actions`, decomposes 1D and small `k`-dim
//! subspace quotients into orbits, solves representative quotients with
//! bounded recursion (`depth <= 1` for Mode A), and tries:
//! - Mode A (`BoundedDual`): mixed `(0, u[x])` box-bounded dual combining
//!   `PencilDual` cuts and transported `Subspace` cuts with optimal `price >= 0`.
//! - Mode B (`HighCostTree`): greedy clique-cover branch-and-bound over
//!   factor/Koszul `BlockMap` flattenings with `F > r`.
//!
//! Every emitted `Step::SubspaceConflict` is verified zero-trust via
//! `sudriter_cert::verify` before returning.
use super::*;
use std::collections::{HashSet, VecDeque};
use sudriter_cert::{
    image,
    inverse_triple::oriented,
    orbit_transport::Action,
    pencil_dual::{MAX_BLOCK_DIM, MAX_BLOCK_SIZE, WeightedCut, block_flat_rank},
    subspace_conflict::{
        BlockMap, BoundedDual, Conclusion, DualCut, MAX_CUTS, MAX_REPS, Rep, RepMeta, TreeNode,
        Witness, meta_bytes, meta_bytes_len, pack_conclusion, rref_basis, subspace_quotient_map,
        verify_meta, verify_subspace_closure,
    },
};

pub const MAX_MODE_A_DIM: usize = 6;
pub const MAX_MODE_B_DIM: usize = 9;
const MAX_SIMPLEX_ITERS: usize = 2500;
const MAX_TREE_SEARCH_NODES: usize = 4096;
const MAX_SUBSPACE_ORBITS: usize = 64;

pub struct SubspaceConflict;

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

pub(crate) fn filter_relevant_actions(t: &TensorF2, n: usize, actions: &[Action]) -> Vec<Action> {
    let units = orbit_transport::units(n);
    actions
        .iter()
        .filter(|act| {
            (0..3).any(|d| t.dims[d] == n && (act.perm[d] as usize != d || act.rows[d] != units))
        })
        .cloned()
        .collect()
}

pub(crate) fn span_nonzero(basis: &[u32]) -> Vec<usize> {
    let total = 1usize << basis.len();
    let mut out = Vec::with_capacity(total - 1);
    for mask in 1..total {
        let mut x = 0u32;
        let mut m = mask;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            x ^= basis[i];
            m &= m - 1;
        }
        out.push(x as usize);
    }
    out
}

pub(crate) struct SubspaceOrbit {
    pub(crate) rep_axis: u8,
    pub(crate) rep_basis: Vec<u32>,
    pub(crate) members_on_axis: Vec<Vec<u32>>,
}

/// Partition all `k`-dim subspaces (`k in {1, 2}`) on axes of dimension `n` into
/// orbits under `actions`, recording all members lying on `target_axis`.
pub(crate) fn decompose_subspace_orbits(
    t: &TensorF2,
    n: usize,
    k: usize,
    target_axis: usize,
    actions: &[Action],
    stop: &dyn Fn() -> bool,
) -> Option<Vec<SubspaceOrbit>> {
    if k != 1 && k != 2 {
        return None;
    }
    if k == 2 && n > 6 {
        return None;
    }
    let total = 1u32 << n;
    let mut seeds: Vec<(usize, Vec<u32>)> = Vec::new();
    let mut seed_set: HashSet<(usize, Vec<u32>)> = HashSet::new();
    for a in 0..3 {
        if t.dims[a] != n {
            continue;
        }
        if k == 1 {
            for x in 1..total {
                if x & 63 == 0 && stop() {
                    return None;
                }
                let b = vec![x];
                if seed_set.insert((a, b.clone())) {
                    seeds.push((a, b));
                }
            }
        } else {
            for x in 1..total {
                if stop() {
                    return None;
                }
                for y in (x + 1)..total {
                    let b = rref_basis(n, &[x, y]);
                    if b.len() == 2 && seed_set.insert((a, b.clone())) {
                        seeds.push((a, b));
                    }
                }
            }
        }
    }

    let mut transitions: [Vec<(usize, &[u32])>; 3] = Default::default();
    for action in actions {
        for dst in 0..3 {
            if t.dims[dst] == n {
                let src = action.perm[dst] as usize;
                transitions[src].push((dst, action.rows[dst].as_slice()));
            }
        }
    }

    let mut visited: HashSet<(usize, Vec<u32>)> = HashSet::with_capacity(seeds.len());
    let mut queue: VecDeque<(usize, Vec<u32>)> = VecDeque::new();
    let mut orbits = Vec::new();
    let mut mapped = Vec::with_capacity(k);

    for (sa, sb) in seeds {
        if stop() {
            return None;
        }
        let start = (sa, sb);
        if !visited.insert(start.clone()) {
            continue;
        }
        queue.push_back(start.clone());
        let mut rep_axis = start.0 as u8;
        let mut rep_basis = start.1;
        let mut members_on_axis = Vec::new();

        while let Some((cur_a, cur_b)) = queue.pop_front() {
            if (cur_b.as_slice(), cur_a as u8) < (rep_basis.as_slice(), rep_axis) {
                rep_axis = cur_a as u8;
                rep_basis = cur_b.clone();
            }
            if cur_a == target_axis {
                members_on_axis.push(cur_b.clone());
            }
            for &(dst, rows) in &transitions[cur_a] {
                mapped.clear();
                for &v in &cur_b {
                    mapped.push(image(rows, v));
                }
                let next_b = rref_basis(n, &mapped);
                let next_key = (dst, next_b);
                if visited.insert(next_key.clone()) {
                    queue.push_back(next_key);
                }
            }
        }
        if !members_on_axis.is_empty() {
            orbits.push(SubspaceOrbit {
                rep_axis,
                rep_basis,
                members_on_axis,
            });
        }
    }
    Some(orbits)
}

fn slice_budget(b: &Budget, ms: u64) -> Budget {
    let mut s = b.clone();
    s.frontier = true;
    s.skip_rules |= 1u64 << (RuleId::SubspaceConflict as usize);
    s.until = s.until.min(Instant::now() + Duration::from_millis(ms));
    s.nodes = s.nodes.min(50_000);
    s
}

/// Try fast Tier-0 rules (plus `Flat`) on `(q, cap)` with optional axis swap.
fn try_tier0(q: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() {
        return None;
    }
    let ranks = q.ranks();
    if let Some(a) = ranks.iter().position(|&rk| rk > cap) {
        return Some(Step::Flat(a as u8));
    }
    fast_lower_exclude(q, cap, b)
}

/// Try Tier-1 rules (optionally including `OrbitTransport`, excluding `SubspaceConflict`) on `(q, cap)`.
fn try_tier1(
    q: &TensorF2,
    cap: usize,
    b: &Budget,
    fast_only: bool,
    include_orbit: bool,
) -> Option<Step> {
    if b.expired() {
        return None;
    }
    let d = q.dims;
    let axis = usize::from(d[1] > d[0]);
    if d[axis] > d[2] {
        let mut order = [0, 1, 2];
        order.swap(2, axis);
        let mut child = b.clone();
        child.axes = order;
        let step = try_tier1(&q.permute(order), cap, &child, fast_only, include_orbit)?;
        return Some(Step::Swap(axis as u8, Box::new(step)));
    }
    let mut node = NodeState::new(q.clone(), cap);
    let mut nb = b.clone();
    nb.frontier = false;
    nb.skip_rules |= 1u64 << (RuleId::SubspaceConflict as usize);
    let mut rules: Vec<&dyn Rule> = vec![
        &multiplicity::Multiplicity,
        &tight_cover::TightCover,
        &q4::Q4,
        &labels_2a::Labels2A,
        &quotient::Quotient,
        &restricted_rq::RestrictedRQ,
        &shared_products::SharedProducts,
    ];
    if include_orbit {
        rules.push(&orbit_transport::OrbitTransport);
    }
    for rule in rules {
        if nb.expired() {
            return None;
        }
        let mut rslice = nb.clone();
        let ms = if rule.id() == RuleId::OrbitTransport {
            if fast_only { 100 } else { 1500 }
        } else if fast_only {
            25
        } else {
            120
        };
        rslice.until = rslice.until.min(Instant::now() + Duration::from_millis(ms));
        if let Excluded(step) = dispatch(rule, &mut node, EventMask::ROOT, &rslice) {
            return Some(step);
        }
    }
    None
}

/// Solve a single subspace representative quotient `q` at exact target `cap`.
/// When `depth == 0`, allows one level of nested Mode A `SubspaceConflict`
/// (closing `MM 2x3x5 d=4 orb=168 cap=20` and `MM 2x3x3 / rk2 cap=13`).
fn solve_rep_at_cap(q: &TensorF2, cap: usize, depth: usize, b: &Budget, fast_only: bool) -> Option<Step> {
    if b.expired() || cap >= q.bits.len() {
        return None;
    }
    let fast_b = slice_budget(b, if fast_only { 20 } else { 80 });
    if let Some(step) = try_tier0(q, cap, &fast_b) {
        return Some(step);
    }
    let t1_b = slice_budget(b, if fast_only { 100 } else { 1600 });
    if let Some(step) = try_tier1(q, cap, &t1_b, fast_only, true) {
        return Some(step);
    }
    if depth == 0 && cap >= 2 && !b.expired() {
        let mut nested_b = b.clone();
        nested_b.frontier = false;
        nested_b.skip_rules = 0;
        if fast_only {
            nested_b.until = nested_b.until.min(Instant::now() + Duration::from_millis(450));
        }
        if let Some(step) = search_mode_a(q, cap, depth + 1, &nested_b) {
            return Some(step);
        }
    }
    None
}

/// Fast PencilDual (run once — cap-independent!) + Tier-0 baseline bound for a 1D quotient `q`.
fn fast_rep_bound(q: &TensorF2, max_cap: usize, b: &Budget) -> Option<(u16, Step)> {
    if b.expired() || max_cap >= q.bits.len() {
        return None;
    }
    let ranks = q.ranks();
    let (flat_axis, &flat_lb) = ranks.iter().enumerate().max_by_key(|(_, rk)| *rk)?;
    if flat_lb > max_cap {
        return Some((max_cap as u16, Step::Flat(flat_axis as u8)));
    }
    let mut best: (usize, Step) = (flat_lb - 1, Step::Flat(flat_axis as u8));

    // Run PencilDual once (its bound does not depend on `cap`), tightly bounded so d=6 stays fast.
    let pd_b = slice_budget(b, 10);
    if let Some((lb, axis, w)) = pencil_dual::lower_bound_until(q, Some(max_cap), &pd_b)
        && lb > best.0 + 1
    {
        let cap = (lb - 1).min(max_cap);
        let step = Step::PencilDual(axis, w);
        if sudriter_cert::verify(q, cap, &step).is_ok() {
            best = (cap, step);
        }
    }
    if best.0 == max_cap {
        return Some((best.0 as u16, best.1));
    }

    // Run remaining Tier-0 rules without re-running PencilDual.
    let floor_cap = (best.0 + 1).max(max_cap.saturating_sub(4));
    let mut t0_b = slice_budget(b, 15);
    t0_b.skip_rules |= 1u64 << (RuleId::PencilDual as usize);
    for cap in (floor_cap..=max_cap).rev() {
        if t0_b.expired() {
            break;
        }
        if let Some(step) = fast_lower_exclude(q, cap, &t0_b) {
            best = (cap, step);
            break;
        }
    }
    Some((best.0 as u16, best.1))
}

fn prove_mode_b_from_metas(
    t: &TensorF2,
    r: usize,
    axis: usize,
    actions: &[Action],
    phi: &BlockMap,
    rep_metas: &[RepMeta],
    node_limit: usize,
) -> Option<Conclusion> {
    if rep_metas.is_empty() || rep_metas.len() > MAX_REPS {
        return None;
    }
    let ot = oriented(t, axis);
    let (p, q) = (phi.p as usize, phi.q as usize);
    let f = block_flat_rank(&ot, p, q, &phi.phi).ok()?;
    if f <= r {
        return None;
    }
    let deficit = f - r;
    let n = t.dims[axis];
    let v_len = 1usize << n;
    let exc = block_exc_vec(n, p, q, &phi.phi);
    let h_verts: Vec<usize> = (1..v_len).filter(|&x| exc[x] > 0).collect();
    let mut in_h = vec![false; v_len];
    for &x in &h_verts {
        in_h[x] = true;
    }
    let subspaces = verify_subspace_closure(t, axis, actions, rep_metas).ok()?;
    let mut u_cap = vec![r as u16; v_len];
    u_cap[0] = 0;
    let mut in_unit = vec![false; v_len];
    let mut adj_sets: Vec<HashSet<usize>> = vec![HashSet::new(); v_len];
    for (basis, l_s) in &subspaces {
        let cap_u = r.saturating_sub(*l_s) as u16;
        let sp = span_nonzero(basis);
        for &x in &sp {
            u_cap[x] = u_cap[x].min(cap_u);
            if cap_u <= 1 {
                in_unit[x] = true;
            }
        }
        if cap_u <= 1 {
            let h_sp: Vec<usize> = sp.into_iter().filter(|&x| in_h[x]).collect();
            for i in 0..h_sp.len() {
                for j in (i + 1)..h_sp.len() {
                    adj_sets[h_sp[i]].insert(h_sp[j]);
                    adj_sets[h_sp[j]].insert(h_sp[i]);
                }
            }
        }
    }
    let adj: Vec<Vec<usize>> = adj_sets
        .iter()
        .map(|s| {
            let mut v: Vec<usize> = s.iter().copied().collect();
            v.sort_unstable();
            v
        })
        .collect();
    let mut lo = vec![0u16; v_len];
    let mut hi = u_cap;
    let mut nodes_left = node_limit;
    let nodes = prove_high_cost_tree(
        &h_verts,
        &exc,
        &in_unit,
        &adj,
        &mut lo,
        &mut hi,
        deficit,
        &mut nodes_left,
        0,
    )?;
    Some(Conclusion::HighCostTree {
        phi: phi.clone(),
        nodes,
    })
}

/// Check whether `phi` could still close if all provided non-feasible candidate reps refuted.
pub(crate) fn can_close_mode_b_optimistic(
    t: &TensorF2,
    r: usize,
    axis: usize,
    actions: &[Action],
    phi: &BlockMap,
    candidate_metas: &[RepMeta],
) -> bool {
    prove_mode_b_from_metas(t, r, axis, actions, phi, candidate_metas, 1024).is_some()
}

/// Try closing a Frontier DAG `SubspaceSplitState` from its currently refuted `RepMeta`s.
/// Returns `(selected_indices_in_order, conclusion_bytes)` after zero-trust `verify_meta`.
pub(crate) fn try_close_split_meta(
    t: &TensorF2,
    r: usize,
    axis: usize,
    actions: &[Action],
    phi: Option<&BlockMap>,
    refuted_metas: &[RepMeta],
    b: &Budget,
) -> Option<(Vec<usize>, Vec<u8>)> {
    if refuted_metas.is_empty() || refuted_metas.len() > MAX_REPS || b.expired() {
        return None;
    }
    let n = t.dims[axis];
    // Deduplicate by `(rep_axis, basis)` keeping the highest proven `cap` (tightest lower bound).
    let mut chosen: Vec<usize> = Vec::with_capacity(refuted_metas.len());
    let mut by_key: std::collections::HashMap<(u8, &[u32]), usize> =
        std::collections::HashMap::new();
    for (idx, meta) in refuted_metas.iter().enumerate() {
        if t.dims[meta.rep_axis as usize] != n || usize::from(meta.cap) >= r {
            continue;
        }
        let key = (meta.rep_axis, meta.basis.as_slice());
        if let Some(&pos) = by_key.get(&key) {
            if meta.cap > refuted_metas[chosen[pos]].cap {
                chosen[pos] = idx;
            }
        } else {
            by_key.insert(key, chosen.len());
            chosen.push(idx);
        }
    }
    if chosen.is_empty() {
        return None;
    }
    let selected: Vec<RepMeta> = chosen.iter().map(|&i| refuted_metas[i].clone()).collect();
    let conclusion = match phi {
        Some(block_map) => {
            prove_mode_b_from_metas(t, r, axis, actions, block_map, &selected, MAX_TREE_SEARCH_NODES)?
        }
        None => try_close_mode_a_conclusion(t, axis, r, actions, &selected, b)?,
    };
    let cb = pack_conclusion(&conclusion).ok()?;
    if meta_bytes_len(actions, &selected, cb.len())
        > sudriter_cert::subspace_conflict::MAX_BYTES
    {
        return None;
    }
    verify_meta(t, axis, r, actions, &selected, &cb).ok()?;
    Some((chosen, cb))
}

fn try_close_mode_a_conclusion(
    t: &TensorF2,
    axis: usize,
    r: usize,
    rel_actions: &[Action],
    rep_metas: &[RepMeta],
    b: &Budget,
) -> Option<Conclusion> {
    let n = t.dims[axis];
    let subspaces = verify_subspace_closure(t, axis, rel_actions, rep_metas).ok()?;
    let v_len = 1usize << n;
    let mut u = vec![r as u16; v_len];
    u[0] = 0;
    for (basis, l_s) in &subspaces {
        let cap_s = r.saturating_sub(*l_s) as u16;
        for x in span_nonzero(basis) {
            u[x] = u[x].min(cap_s);
        }
    }

    // Fast check: single Subspace cut at price = 0 (closes sum u < r immediately).
    for (s_idx, (_basis, l_s)) in subspaces.iter().enumerate() {
        let mut load = vec![1u16; v_len - 1];
        for x in span_nonzero(&subspaces[s_idx].0) {
            load[x - 1] = 0;
        }
        let cand = DualCandidate {
            demand: *l_s as u64,
            load,
            cut: DualCut::Subspace {
                weight: 1,
                subspace_idx: s_idx as u16,
            },
        };
        if let Some(price) = find_winning_price(&[cand], &[(0, 1)], &u, r) {
            let conclusion = Conclusion::BoundedDual(BoundedDual {
                price,
                cuts: vec![DualCut::Subspace {
                    weight: 1,
                    subspace_idx: s_idx as u16,
                }],
            });
            if meta_bytes(rel_actions, rep_metas, &conclusion).is_ok() {
                return Some(conclusion);
            }
        }
    }

    // Full bounded dual combining Subspace cuts + PencilDual cuts.
    let mut candidates = Vec::new();
    for (s_idx, (basis, l_s)) in subspaces.iter().enumerate() {
        let mut load = vec![1u16; v_len - 1];
        for x in span_nonzero(basis) {
            load[x - 1] = 0;
        }
        candidates.push(DualCandidate {
            demand: *l_s as u64,
            load,
            cut: DualCut::Subspace {
                weight: 1,
                subspace_idx: s_idx as u16,
            },
        });
    }
    let ot = oriented(t, axis);
    if let Some(pcands) = pencil_dual::collect_candidates(&ot, &|| b.expired()) {
        for pc in pcands {
            candidates.push(DualCandidate {
                demand: pc.demand as u64,
                load: pc.load.into_iter().map(u16::from).collect(),
                cut: DualCut::Pencil(WeightedCut {
                    weight: 1,
                    cut: pc.cut,
                }),
            });
        }
    }
    if let Some(dual) = solve_bounded_dual_lp(&candidates, &u, r, &|| b.expired()) {
        let conclusion = Conclusion::BoundedDual(dual);
        if meta_bytes(rel_actions, rep_metas, &conclusion).is_ok() {
            return Some(conclusion);
        }
    }
    None
}

/// Try to close Mode A (`BoundedDual`) given current `(rel_actions, reps)`.
fn try_close_mode_a(
    t: &TensorF2,
    axis: usize,
    r: usize,
    rel_actions: &[Action],
    reps: &[Rep],
    b: &Budget,
) -> Option<Step> {
    let rep_metas: Vec<RepMeta> = reps.iter().map(|rep| rep.meta.clone()).collect();
    let conclusion = try_close_mode_a_conclusion(t, axis, r, rel_actions, &rep_metas, b)?;
    let step = Step::SubspaceConflict(
        axis as u8,
        Box::new(Witness {
            actions: rel_actions.to_vec(),
            reps: reps.to_vec(),
            conclusion,
        }),
    );
    sudriter_cert::verify(t, r, &step).ok()?;
    Some(step)
}

fn try_orbit_transport(q: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() {
        return None;
    }
    let mut nb = b.clone();
    nb.frontier = false;
    nb.skip_rules &= !(1u64 << (RuleId::OrbitTransport as usize));
    let mut node = NodeState::new(q.clone(), cap);
    if let Excluded(step) = dispatch(&orbit_transport::OrbitTransport, &mut node, EventMask::ROOT, &nb) {
        return Some(step);
    }
    None
}

struct DualCandidate {
    demand: u64,
    /// Load per vector `x in 1..V`.
    load: Vec<u16>,
    cut: DualCut,
}

/// Evaluate exact `price` options in `u128` for a candidate integer weight vector.
/// For fixed `W[x]`, `f(p) = r * p + sum_x u[x] * max(0, W[x] - p)` is convex
/// piecewise-linear, so its minimum over integers `p >= 0` is attained at `p = 0`
/// or some `W[x]`.
fn find_winning_price(
    candidates: &[DualCandidate],
    weights: &[(usize, u32)],
    u: &[u16],
    r: usize,
) -> Option<u64> {
    let v_len = u.len();
    let mut w = vec![0u128; v_len];
    let mut demand = 0u128;
    for &(idx, wt) in weights {
        let wu = u128::from(wt);
        demand = demand.checked_add(wu.checked_mul(u128::from(candidates[idx].demand))?)?;
        let load = &candidates[idx].load;
        for x in 1..v_len {
            let c = u128::from(load[x - 1]);
            if c > 0 {
                w[x] = w[x].checked_add(wu.checked_mul(c)?)?;
            }
        }
    }
    let mut prices: Vec<u128> = Vec::with_capacity(v_len);
    prices.push(0);
    for &wx in &w[1..] {
        if wx <= u128::from(u64::MAX) {
            prices.push(wx);
        }
    }
    prices.sort_unstable();
    prices.dedup();
    let ru = r as u128;
    for p in prices {
        let mut rhs = ru.checked_mul(p)?;
        let mut ok = true;
        for x in 1..v_len {
            let excess = u128::from(u[x]).checked_mul(w[x].saturating_sub(p));
            match excess.and_then(|e| rhs.checked_add(e)) {
                Some(v) => rhs = v,
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && demand > rhs {
            return Some(p as u64);
        }
    }
    None
}

/// Bounded dual LP (zero Phase I, origin `y = 0, z = 0` always feasible):
///   maximize   sum_j d_j y_j - sum_{x in active} u[x] z_x
///   subject to sum_j load_j(x) y_j - z_x <= 1   for each x with u[x] > 0,
///              sum_j y_j <= 10_000,
///              y_j >= 0, z_x >= 0.
///
/// The `sum_j y_j <= 10_000` cap keeps the tableau bounded even when the primal
/// is infeasible (corresponding to a `price = 0` Farkas certificate).
fn solve_bounded_dual_lp(
    candidates: &[DualCandidate],
    u: &[u16],
    r: usize,
    stop: &dyn Fn() -> bool,
) -> Option<BoundedDual> {
    let active_x: Vec<usize> = (1..u.len()).filter(|&x| u[x] > 0).collect();
    if active_x.is_empty() {
        return Some(BoundedDual {
            price: 0,
            cuts: vec![DualCut::Pencil(WeightedCut {
                weight: 1,
                cut: candidates[0].cut_as_pencil()?,
            })],
        });
    }
    let n_cuts = candidates.len();
    if n_cuts == 0 {
        return None;
    }

    // Fast path: check every single cut alone at optimal price (instant 1-cut UNSAT).
    for (idx, _cand) in candidates.iter().enumerate() {
        if let Some(price) = find_winning_price(candidates, &[(idx, 1)], u, r) {
            return Some(BoundedDual {
                price,
                cuts: vec![candidates[idx].with_weight(1)],
            });
        }
    }

    // Limit columns if huge.
    let mut keep: Vec<usize> = (0..n_cuts).collect();
    if keep.len() > 256 {
        keep.sort_by(|&a, &b| {
            let sa = candidates[a].demand as f64
                / (1.0
                    + active_x
                        .iter()
                        .map(|&x| f64::from(candidates[a].load[x - 1]))
                        .sum::<f64>());
            let sb = candidates[b].demand as f64
                / (1.0
                    + active_x
                        .iter()
                        .map(|&x| f64::from(candidates[b].load[x - 1]))
                        .sum::<f64>());
            sb.total_cmp(&sa)
        });
        keep.truncate(256);
    }

    let ny = keep.len();
    let nz = active_x.len();
    let n_cols = ny + nz;
    let n_rows = nz + 1;
    let stride = n_cols + 1;
    let mut tab = vec![0.0f64; (n_rows + 1) * stride];
    for (row, &x) in active_x.iter().enumerate() {
        let base = row * stride;
        for (j, &cidx) in keep.iter().enumerate() {
            tab[base + j] = f64::from(candidates[cidx].load[x - 1]);
        }
        tab[base + ny + row] = -1.0;
        tab[base + n_cols] = 1.0;
    }
    // Cap sum_j y_j <= 1e4.
    let cap_base = nz * stride;
    for j in 0..ny {
        tab[cap_base + j] = 1.0;
    }
    tab[cap_base + n_cols] = 1e4;

    let obj_base = n_rows * stride;
    for (j, &cidx) in keep.iter().enumerate() {
        tab[obj_base + j] = -(candidates[cidx].demand as f64);
    }
    for (i, &x) in active_x.iter().enumerate() {
        tab[obj_base + ny + i] = f64::from(u[x]);
    }

    let mut basic: Vec<usize> = (0..n_rows).map(|i| n_cols + i).collect();
    let mut nonbasic: Vec<usize> = (0..n_cols).collect();

    for iter in 0..MAX_SIMPLEX_ITERS {
        if iter & 63 == 0 && stop() {
            return None;
        }
        let mut best_c = -1e-9;
        let mut enter = None;
        for k in 0..n_cols {
            let v = tab[obj_base + k];
            if v < best_c {
                best_c = v;
                enter = Some(k);
            }
        }
        let Some(enter) = enter else {
            break;
        };
        let mut best_ratio = f64::INFINITY;
        let mut leave = None;
        for row in 0..n_rows {
            let base = row * stride;
            let a_re = tab[base + enter];
            if a_re > 1e-10 {
                let ratio = tab[base + n_cols] / a_re;
                let tie = (ratio - best_ratio).abs() <= 1e-12
                    && leave.is_none_or(|lv| basic[row] < basic[lv]);
                if ratio < best_ratio - 1e-12 || tie {
                    best_ratio = ratio;
                    leave = Some(row);
                }
            }
        }
        let Some(leave) = leave else {
            return None;
        };
        let lbase = leave * stride;
        let inv_piv = 1.0 / tab[lbase + enter];
        for k in 0..=n_cols {
            tab[lbase + k] *= inv_piv;
        }
        tab[lbase + enter] = inv_piv;
        for row in 0..=n_rows {
            if row == leave {
                continue;
            }
            let rbase = row * stride;
            let factor = tab[rbase + enter];
            if factor.abs() < 1e-14 {
                tab[rbase + enter] = 0.0;
                continue;
            }
            for k in 0..=n_cols {
                if k != enter {
                    tab[rbase + k] -= factor * tab[lbase + k];
                }
            }
            tab[rbase + enter] = -factor * inv_piv;
        }
        std::mem::swap(&mut basic[leave], &mut nonbasic[enter]);
    }

    let mut y = vec![0.0f64; ny];
    for row in 0..n_rows {
        if basic[row] < ny {
            y[basic[row]] = tab[row * stride + n_cols].max(0.0);
        }
    }
    let mut nz_idx: Vec<usize> = (0..ny).filter(|&j| y[j] > 1e-7).collect();
    if nz_idx.is_empty() {
        return None;
    }
    nz_idx.sort_by(|&a, &b| y[b].total_cmp(&y[a]));
    nz_idx.truncate(MAX_CUTS);
    let max_y = y[nz_idx[0]];
    if max_y <= 0.0 || !max_y.is_finite() {
        return None;
    }

    for scale in [1.0f64, 12.0, 24.0, 60.0, 120.0, 1000.0, 10_000.0] {
        let mut weights: Vec<(usize, u32)> = nz_idx
            .iter()
            .filter_map(|&j| {
                let wt = ((y[j] / max_y) * scale).round();
                (wt >= 1.0 && wt <= f64::from(u32::MAX / 2)).then_some((keep[j], wt as u32))
            })
            .collect();
        if weights.is_empty() {
            continue;
        }
        let g = weights.iter().fold(0u32, |acc, &(_, w)| gcd(acc, w));
        if g > 1 {
            for (_, w) in &mut weights {
                *w /= g;
            }
        }
        if let Some(price) = find_winning_price(candidates, &weights, u, r) {
            let cuts = weights
                .into_iter()
                .map(|(cidx, wt)| candidates[cidx].with_weight(wt))
                .collect();
            return Some(BoundedDual { price, cuts });
        }
    }
    None
}

impl DualCandidate {
    fn cut_as_pencil(&self) -> Option<sudriter_cert::pencil_dual::Cut> {
        match &self.cut {
            DualCut::Pencil(wc) => Some(wc.cut.clone()),
            DualCut::Subspace { .. } => None,
        }
    }

    fn with_weight(&self, weight: u32) -> DualCut {
        match &self.cut {
            DualCut::Pencil(wc) => DualCut::Pencil(WeightedCut {
                weight,
                cut: wc.cut.clone(),
            }),
            DualCut::Subspace { subspace_idx, .. } => DualCut::Subspace {
                weight,
                subspace_idx: *subspace_idx,
            },
        }
    }
}

fn search_mode_a(t: &TensorF2, r: usize, depth: usize, b: &Budget) -> Option<Step> {
    if r < 2 || r >= t.bits.len() || b.expired() {
        return None;
    }
    let sym_b = slice_budget(b, 80);
    let actions = orbit_transport::discover_actions(t, &sym_b);

    let mut axes: Vec<usize> = (0..3)
        .filter(|&a| (3..=MAX_MODE_A_DIM).contains(&t.dims[a]))
        .collect();
    axes.sort_by_key(|&a| t.dims[a]);

    for axis in axes {
        if b.expired() {
            return None;
        }
        let n = t.dims[axis];
        if n > 5 && actions.is_empty() {
            continue;
        }
        let rel_actions = filter_relevant_actions(t, n, &actions);
        let orbits = decompose_subspace_orbits(t, n, 1, axis, &rel_actions, &|| b.expired())?;
        if orbits.is_empty() || orbits.len() > MAX_REPS {
            continue;
        }
        // On dim 6 without strong compression, skip Mode A to reserve budget for Mode B.
        if n == 6 && orbits.len() > 16 {
            continue;
        }

        let mut reps = Vec::with_capacity(orbits.len());
        let mut qs = Vec::with_capacity(orbits.len());
        let mut contr_sums = Vec::with_capacity(orbits.len());
        let mut any_strong = false;

        // Pass 1: fast Tier-0 + PencilDual baseline across ALL orbits (deduped by exact tensor).
        let mut fast_cache: std::collections::HashMap<([usize; 3], Vec<u32>), (u16, Step)> =
            std::collections::HashMap::new();
        for orb in &orbits {
            if b.expired() {
                return None;
            }
            let ra = orb.rep_axis as usize;
            let qmap = subspace_quotient_map(n, &orb.rep_basis);
            let q = t.map(ra, &qmap);
            let q_dim = q.dims[ra];
            let csum: usize = if q_dim <= 6 {
                (1u32..(1u32 << q_dim))
                    .map(|u| rank(q.contraction(ra, u)))
                    .sum()
            } else {
                0
            };
            let key = (q.dims, q.bits.clone());
            let (cap, proof) = if let Some(cached) = fast_cache.get(&key) {
                cached.clone()
            } else {
                let res = fast_rep_bound(&q, r - 1, b)?;
                fast_cache.insert(key, res.clone());
                res
            };
            if usize::from(cap) + 1 >= r - 2 {
                any_strong = true;
            }
            let meta = RepMeta {
                rep_axis: orb.rep_axis,
                basis: orb.rep_basis.clone(),
                cap,
            };
            reps.push(Rep { meta, proof });
            qs.push(q);
            contr_sums.push(csum);
        }
        if any_strong
            && let Some(step) = try_close_mode_a(t, axis, r, &rel_actions, &reps, b)
        {
            return Some(step);
        }

        // Pass 2: upgrade un-banned orbits with OrbitTransport first (highest contraction sum first),
        // then remaining Tier-1 rules, re-checking Mode A after each lift!
        let mut upgrade_order: Vec<usize> = (0..orbits.len())
            .filter(|&i| usize::from(reps[i].meta.cap) < r - 1)
            .collect();
        upgrade_order.sort_by(|&a, &b| contr_sums[b].cmp(&contr_sums[a]).then(a.cmp(&b)));

        let mut tier1_cache: std::collections::HashMap<([usize; 3], Vec<u32>, usize), Step> =
            std::collections::HashMap::new();
        for use_full_tier1 in [false, true] {
            for &i in &upgrade_order {
                if b.expired() || usize::from(reps[i].meta.cap) >= r - 1 {
                    continue;
                }
                let q = &qs[i];
                let old_cap = usize::from(reps[i].meta.cap);
                let floor_cap = (old_cap + 1).max(r.saturating_sub(3));
                let mut upgraded = false;
                for cap in (floor_cap..r).rev() {
                    if b.expired() {
                        break;
                    }
                    let ckey = (q.dims, q.bits.clone(), cap);
                    let step = if let Some(cached) = tier1_cache.get(&ckey) {
                        Some(cached.clone())
                    } else {
                        let s = if !use_full_tier1 {
                            let mut ob = b.clone();
                            ob.until = ob.until.min(Instant::now() + Duration::from_millis(150));
                            try_orbit_transport(q, cap, &ob)
                        } else {
                            let tb = slice_budget(b, 80);
                            try_tier1(q, cap, &tb, true, false)
                        };
                        if let Some(ref p) = s
                            && sudriter_cert::verify(q, cap, p).is_ok()
                        {
                            tier1_cache.insert(ckey, p.clone());
                        }
                        s
                    };
                    if let Some(proof) = step
                        && sudriter_cert::verify(q, cap, &proof).is_ok()
                    {
                        reps[i].meta.cap = cap as u16;
                        reps[i].proof = proof;
                        upgraded = true;
                        break;
                    }
                }
                if upgraded
                    && let Some(step) = try_close_mode_a(t, axis, r, &rel_actions, &reps, b)
                {
                    return Some(step);
                }
            }
        }
        let _ = depth;
    }
    None
}

pub(crate) fn block_exc_vec(n: usize, p: usize, q: usize, phi: &[u32]) -> Vec<u16> {
    let v_len = 1usize << n;
    let mut exc = vec![0u16; v_len];
    let mut rows = [0u32; MAX_BLOCK_DIM];
    for (x, slot) in exc.iter_mut().enumerate().skip(1) {
        for (i, rslot) in rows[..p].iter_mut().enumerate() {
            let mut rm = 0u32;
            for j in 0..q {
                rm |= parity(phi[i * q + j], x as u32) << j;
            }
            *rslot = rm;
        }
        *slot = (rank(rows[..p].iter().copied()) as u16).saturating_sub(1);
    }
    exc
}

pub(crate) fn candidate_block_maps(ot: &TensorF2, r: usize) -> Vec<(usize, BlockMap, Vec<u16>)> {
    let [n, b, c] = ot.dims;
    let mut maps: Vec<(usize, BlockMap, Vec<u16>)> = Vec::new();
    let mut seen: HashSet<(usize, Vec<u16>)> = HashSet::new();

    // Rectangular factor grids p * q == n (both row-major and column-major).
    for p in 2..n {
        if n % p != 0 {
            continue;
        }
        let q = n / p;
        if p > MAX_BLOCK_DIM
            || q > MAX_BLOCK_DIM
            || p * b > MAX_BLOCK_SIZE
            || q * c > MAX_BLOCK_SIZE
        {
            continue;
        }
        for col_major in [false, true] {
            let mut phi = Vec::with_capacity(p * q);
            for i in 0..p {
                for j in 0..q {
                    let bit = if col_major { j * p + i } else { i * q + j };
                    phi.push(1u32 << bit);
                }
            }
            if let Ok(f) = block_flat_rank(ot, p, q, &phi)
                && f > r
            {
                let exc = block_exc_vec(n, p, q, &phi);
                if exc.iter().any(|&e| e > 0) && seen.insert((f, exc.clone())) {
                    maps.push((
                        f,
                        BlockMap {
                            p: p as u8,
                            q: q as u8,
                            phi,
                        },
                        exc,
                    ));
                }
            }
        }
    }

    // Koszul maps Lambda^1 -> Lambda^2 for n in 4..=6.
    if (4..=6).contains(&n) {
        let rows_s: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
        let cols_s: Vec<u32> = (0..(1u32 << n)).filter(|s| s.count_ones() == 2).collect();
        let (p, q) = (rows_s.len(), cols_s.len());
        if p <= MAX_BLOCK_DIM
            && q <= MAX_BLOCK_DIM
            && p * b <= MAX_BLOCK_SIZE
            && q * c <= MAX_BLOCK_SIZE
        {
            let mut phi = Vec::with_capacity(p * q);
            for &rs in &rows_s {
                for &cs in &cols_s {
                    phi.push(if rs & cs == rs { cs ^ rs } else { 0 });
                }
            }
            if let Ok(f) = block_flat_rank(ot, p, q, &phi)
                && f > r
            {
                let exc = block_exc_vec(n, p, q, &phi);
                if exc.iter().any(|&e| e > 0) && seen.insert((f, exc.clone())) {
                    maps.push((
                        f,
                        BlockMap {
                            p: p as u8,
                            q: q as u8,
                            phi,
                        },
                        exc,
                    ));
                }
            }
        }
    }

    // Prefer compact factor grids (small |H_phi|, low excess) ahead of Koszul maps.
    maps.sort_by(|a, b| {
        let max_a = a.2.iter().copied().max().unwrap_or(0);
        let max_b = b.2.iter().copied().max().unwrap_or(0);
        let ha = a.2.iter().filter(|&&e| e > 0).count();
        let hb = b.2.iter().filter(|&&e| e > 0).count();
        max_a
            .cmp(&max_b)
            .then(ha.cmp(&hb))
            .then((a.0 - r).cmp(&(b.0 - r)))
    });
    maps
}

/// Greedy clique-cover branch-and-bound proving
/// `sum_{x in H_phi} m(x) * exc[x] < deficit`.
fn prove_high_cost_tree(
    h_verts: &[usize],
    exc: &[u16],
    in_unit: &[bool],
    adj: &[Vec<usize>],
    lo: &mut [u16],
    hi: &mut [u16],
    deficit: usize,
    nodes_left: &mut usize,
    depth: usize,
) -> Option<Vec<TreeNode>> {
    if *nodes_left == 0 || depth > 64 {
        return None;
    }
    *nodes_left -= 1;

    let mut picked_ub = 0usize;
    let mut rem: Vec<usize> = Vec::new();
    let mut all_unit = true;
    for &x in h_verts {
        if lo[x] > 0 {
            picked_ub = picked_ub.saturating_add(usize::from(hi[x]) * usize::from(exc[x]));
        } else if hi[x] > 0 {
            rem.push(x);
            if hi[x] > 1 && !in_unit[x] {
                all_unit = false;
            }
        }
    }
    if picked_ub >= deficit {
        return None;
    }
    if rem.is_empty() {
        return Some(vec![TreeNode::CliqueCover { cliques: vec![] }]);
    }

    // Fast greedy clique cover when every active remaining vertex is unit-bounded.
    if all_unit {
        let mut active: HashSet<usize> = rem.iter().copied().collect();
        let mut order = rem.clone();
        order.sort_by(|&a, &b| {
            let da = adj[a].iter().filter(|y| active.contains(y)).count();
            let db = adj[b].iter().filter(|y| active.contains(y)).count();
            exc[b].cmp(&exc[a]).then(db.cmp(&da)).then(a.cmp(&b))
        });

        let mut cliques: Vec<Vec<u32>> = Vec::new();
        let mut clq_ub = 0usize;
        for v in order {
            if !active.remove(&v) {
                continue;
            }
            let mut clq = vec![v as u32];
            let mut max_e = usize::from(exc[v]);
            let mut cand: Vec<usize> = adj[v]
                .iter()
                .copied()
                .filter(|y| active.contains(y))
                .collect();
            while !cand.is_empty() {
                let cand_set: HashSet<usize> = cand.iter().copied().collect();
                cand.sort_by(|&a, &b| {
                    let da = adj[a].iter().filter(|y| cand_set.contains(y)).count();
                    let db = adj[b].iter().filter(|y| cand_set.contains(y)).count();
                    exc[b].cmp(&exc[a]).then(db.cmp(&da)).then(a.cmp(&b))
                });
                let u = cand.remove(0);
                active.remove(&u);
                clq.push(u as u32);
                max_e = max_e.max(usize::from(exc[u]));
                cand.retain(|y| adj[u].binary_search(y).is_ok());
            }
            clq_ub = clq_ub.saturating_add(max_e);
            cliques.push(clq);
        }
        if picked_ub + clq_ub < deficit && cliques.len() <= sudriter_cert::subspace_conflict::MAX_CLIQUES {
            return Some(vec![TreeNode::CliqueCover { cliques }]);
        }
    }

    // Choose branching vertex: highest conflict degree inside `rem` (prefer unit-bounded).
    let rem_set: HashSet<usize> = rem.iter().copied().collect();
    let best_v = *rem.iter().max_by_key(|&&v| {
        let deg = adj[v].iter().filter(|y| rem_set.contains(y)).count();
        (usize::from(in_unit[v]), deg, exc[v], std::cmp::Reverse(v))
    })?;

    // Branch 1: with best_v (lo = 1; if unit-bounded, hi = 1 and zero conflicting neighbors).
    let old_hi_v = hi[best_v];
    let mut zeroed: Vec<(usize, u16)> = Vec::new();
    lo[best_v] = 1;
    if in_unit[best_v] {
        hi[best_v] = hi[best_v].min(1);
        for &y in &adj[best_v] {
            if y != best_v && hi[y] != 0 && lo[y] == 0 {
                zeroed.push((y, hi[y]));
                hi[y] = 0;
            }
        }
    }
    let with_sub = prove_high_cost_tree(
        h_verts,
        exc,
        in_unit,
        adj,
        lo,
        hi,
        deficit,
        nodes_left,
        depth + 1,
    );
    lo[best_v] = 0;
    hi[best_v] = old_hi_v;
    for (y, old_hy) in zeroed {
        hi[y] = old_hy;
    }
    let with_sub = with_sub?;

    // Branch 2: without best_v (hi = 0).
    hi[best_v] = 0;
    let without_sub = prove_high_cost_tree(
        h_verts,
        exc,
        in_unit,
        adj,
        lo,
        hi,
        deficit,
        nodes_left,
        depth + 1,
    );
    hi[best_v] = old_hi_v;
    let without_sub = without_sub?;

    let mut out = Vec::with_capacity(1 + with_sub.len() + without_sub.len());
    out.push(TreeNode::Branch { v: best_v as u32 });
    out.extend(with_sub);
    out.extend(without_sub);
    Some(out)
}

fn search_mode_b(t: &TensorF2, r: usize, depth: usize, b: &Budget) -> Option<Step> {
    if r < 2 || r >= t.bits.len() || b.expired() {
        return None;
    }
    let sym_b = slice_budget(b, 80);
    let actions = orbit_transport::discover_actions(t, &sym_b);
    let has_sym = !actions.is_empty();

    let mut axes: Vec<usize> = (0..3)
        .filter(|&a| {
            let n = t.dims[a];
            (4..=MAX_MODE_A_DIM).contains(&n) || ((7..=MAX_MODE_B_DIM).contains(&n) && has_sym)
        })
        .collect();
    axes.sort_by_key(|&a| t.dims[a]);

    for axis in axes {
        if b.expired() {
            return None;
        }
        let n = t.dims[axis];
        let ot = oriented(t, axis);
        let block_maps = candidate_block_maps(&ot, r);
        if block_maps.is_empty() {
            continue;
        }
        let rel_actions = filter_relevant_actions(t, n, &actions);
        let v_len = 1usize << n;

        for (f, phi, exc) in block_maps {
            if b.expired() {
                return None;
            }
            let deficit = f - r;
            let h_verts: Vec<usize> = (1..v_len).filter(|&x| exc[x] > 0).collect();
            let mut in_h = vec![false; v_len];
            for &x in &h_verts {
                in_h[x] = true;
            }

            let mut plans: Vec<(usize, bool, Vec<SubspaceOrbit>, Vec<(usize, usize, usize, usize)>)> =
                Vec::new();
            let dims_k: &[usize] = if (4..=6).contains(&n) { &[1, 2] } else { &[1] };
            for &k in dims_k {
                if b.expired() {
                    return None;
                }
                let Some(orbits) =
                    decompose_subspace_orbits(t, n, k, axis, &rel_actions, &|| b.expired())
                else {
                    continue;
                };
                if orbits.len() > MAX_SUBSPACE_ORBITS {
                    continue;
                }

                // Rank orbits by how strongly they cover/conflict on `H_phi`.
                let mut scored: Vec<(usize, usize, usize, usize)> = orbits
                    .iter()
                    .enumerate()
                    .filter_map(|(oid, orb)| {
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
                            None
                        } else {
                            Some((pair_hits, hit_set.len(), orb.members_on_axis.len(), oid))
                        }
                    })
                    .collect();
                scored.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then(b.1.cmp(&a.1))
                        .then(b.2.cmp(&a.2))
                        .then(a.3.cmp(&b.3))
                });
                if !scored.is_empty() {
                    plans.push((k, true, orbits, scored));
                }
            }

            // Order: (k=1, fast), (k=2, fast), (k=1, full), (k=2, full) so both
            // 1D-ban (MM 2x3x3) and 2D-clique (MM 2x3x4 / 2x3x5) close promptly.
            let mut schedule: Vec<(usize, bool)> = Vec::new();
            for p_idx in 0..plans.len() {
                schedule.push((p_idx, true));
            }
            for p_idx in 0..plans.len() {
                schedule.push((p_idx, false));
            }

            struct PlanState {
                reps: Vec<Rep>,
                rep_metas: Vec<RepMeta>,
                u_cap: Vec<u16>,
                in_unit: Vec<bool>,
                adj_sets: Vec<HashSet<usize>>,
                best_cap: Vec<Option<usize>>,
                rep_slot: Vec<Option<usize>>,
            }
            let mut states: Vec<PlanState> = plans
                .iter()
                .map(|(_, _, _, scored)| {
                    let mut u_cap = vec![r as u16; v_len];
                    u_cap[0] = 0;
                    PlanState {
                        reps: Vec::new(),
                        rep_metas: Vec::new(),
                        u_cap,
                        in_unit: vec![false; v_len],
                        adj_sets: vec![HashSet::new(); v_len],
                        best_cap: vec![None; scored.len()],
                        rep_slot: vec![None; scored.len()],
                    }
                })
                .collect();

            for (p_idx, fast_only) in schedule {
                let (k, _, ref orbits, ref scored) = plans[p_idx];
                let st = &mut states[p_idx];
                let rem_orbits = scored.len();
                let target_cap = if k == 1 { r - 1 } else { r - 2 };
                for (pos, &(_, _, _, oid)) in scored.iter().enumerate() {
                    if st.best_cap[pos].is_some_and(|c| c >= target_cap)
                        || b.expired()
                        || (st.rep_slot[pos].is_none() && st.reps.len() >= MAX_REPS)
                    {
                        continue;
                    }
                    let orb = &orbits[oid];
                    let ra = orb.rep_axis as usize;
                    let qmap = subspace_quotient_map(n, &orb.rep_basis);
                    let q = t.map(ra, &qmap);

                    let rem_ms =
                        b.until.saturating_duration_since(Instant::now()).as_millis() as u64;
                    let left = (rem_orbits - pos).clamp(1, 2) as u64;
                    let max_slice = if fast_only {
                        if k == 1 { 120 } else { 650 }
                    } else if k == 1 {
                        2000
                    } else {
                        900
                    };
                    let rep_ms = (rem_ms / left).clamp(30, max_slice);
                    let rep_b = {
                        let mut rb = b.clone();
                        rb.frontier = false;
                        rb.until =
                            rb.until.min(Instant::now() + Duration::from_millis(rep_ms));
                        rb
                    };

                    // For k=1, first try cap = r - 1 (u = 0 ban); fall back to cap = r - 2 (u = 1)
                    // without locking out a later upgrade to r - 1.
                    let found = if k == 1 {
                        if let Some(proof) = solve_rep_at_cap(&q, r - 1, depth, &rep_b, fast_only)
                        {
                            Some((r - 1, proof))
                        } else if st.best_cap[pos].is_none() {
                            solve_rep_at_cap(&q, r - 2, depth, &rep_b, fast_only)
                                .map(|proof| (r - 2, proof))
                        } else {
                            None
                        }
                    } else {
                        solve_rep_at_cap(&q, r - 2, depth, &rep_b, fast_only)
                            .map(|proof| (r - 2, proof))
                    };
                    let Some((cap_s, proof)) = found else {
                        continue;
                    };
                    st.best_cap[pos] = Some(cap_s);
                    let cap_u = r.saturating_sub(cap_s + 1) as u16;
                    let meta = RepMeta {
                        rep_axis: orb.rep_axis,
                        basis: orb.rep_basis.clone(),
                        cap: cap_s as u16,
                    };
                    if let Some(slot) = st.rep_slot[pos] {
                        st.rep_metas[slot] = meta.clone();
                        st.reps[slot] = Rep { meta, proof };
                    } else {
                        st.rep_slot[pos] = Some(st.reps.len());
                        st.rep_metas.push(meta.clone());
                        st.reps.push(Rep { meta, proof });
                    }

                    // Transport `u <= 1` bound / clique across all members of this orbit on `axis`.
                    for basis in &orb.members_on_axis {
                        let sp = span_nonzero(basis);
                        for &x in &sp {
                            st.u_cap[x] = st.u_cap[x].min(cap_u);
                            if cap_u <= 1 {
                                st.in_unit[x] = true;
                            }
                        }
                        if cap_u <= 1 {
                            let h_sp: Vec<usize> = sp.into_iter().filter(|&x| in_h[x]).collect();
                            for i in 0..h_sp.len() {
                                for j in (i + 1)..h_sp.len() {
                                    st.adj_sets[h_sp[i]].insert(h_sp[j]);
                                    st.adj_sets[h_sp[j]].insert(h_sp[i]);
                                }
                            }
                        }
                    }

                    let adj: Vec<Vec<usize>> = st
                        .adj_sets
                        .iter()
                        .map(|s| {
                            let mut v: Vec<usize> = s.iter().copied().collect();
                            v.sort_unstable();
                            v
                        })
                        .collect();
                    let mut lo = vec![0u16; v_len];
                    let mut hi = st.u_cap.clone();
                    let mut nodes_left = MAX_TREE_SEARCH_NODES;
                    if let Some(nodes) = prove_high_cost_tree(
                        &h_verts,
                        &exc,
                        &st.in_unit,
                        &adj,
                        &mut lo,
                        &mut hi,
                        deficit,
                        &mut nodes_left,
                        0,
                    ) {
                        let conclusion = Conclusion::HighCostTree {
                            phi: phi.clone(),
                            nodes,
                        };
                        if meta_bytes(&rel_actions, &st.rep_metas, &conclusion).is_ok() {
                            let step = Step::SubspaceConflict(
                                axis as u8,
                                Box::new(Witness {
                                    actions: rel_actions.clone(),
                                    reps: st.reps.clone(),
                                    conclusion,
                                }),
                            );
                            if sudriter_cert::verify(t, r, &step).is_ok() {
                                return Some(step);
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Try proving `Exclusion(t, cap)` via `SubspaceConflict` (Mode A or Mode B).
pub fn search(t: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() || cap < 2 || cap >= t.bits.len() {
        return None;
    }
    // Mode A first for compact modes (dim 3..=5).
    if t.dims.iter().any(|&n| (3..=5).contains(&n))
        && let Some(step) = search_mode_a(t, cap, 0, b)
    {
        return Some(step);
    }
    // Mode B for block-flattening conflict trees.
    if let Some(step) = search_mode_b(t, cap, 0, b) {
        return Some(step);
    }
    // Fallback Mode A on dim 6 if Mode B didn't close.
    if t.dims.contains(&6) && !b.expired() {
        return search_mode_a(t, cap, 0, b);
    }
    None
}

/// Step upward from `start_lower..=high` using `SubspaceConflict`, stopping on
/// the first open cap so `probe_root_lower` stays fast.
pub fn probe_lower(t: &TensorF2, high: usize, start_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    if start_lower > high || b.expired() {
        return None;
    }
    if !t.dims.iter().any(|&n| (3..=MAX_MODE_A_DIM).contains(&n)) {
        return None;
    }
    let mut best: Option<(usize, Step)> = None;
    for cap in start_lower..=high {
        if b.expired() {
            break;
        }
        let mut sb = b.clone();
        sb.frontier = false;
        if let Some(step) = search(t, cap, &sb)
            && sudriter_cert::verify(t, cap, &step).is_ok()
        {
            best = Some((cap + 1, step));
        } else {
            break;
        }
    }
    best
}

impl Rule for SubspaceConflict {
    fn id(&self) -> RuleId {
        RuleId::SubspaceConflict
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.cap >= 2
            && s.cap < s.tensor.bits.len()
            && s.tensor.dims.iter().any(|&n| {
                (3..=MAX_MODE_A_DIM).contains(&n)
                    || ((7..=MAX_MODE_B_DIM).contains(&n)
                        && orbit_transport::has_fast_symmetry(&s.tensor))
            }))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            return Applicability::Skip;
        }
        self.probe(s, e)
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        match search(s.tensor(), s.cap(), &b) {
            Some(step) => Excluded(step),
            None => Open,
        }
    }
}
