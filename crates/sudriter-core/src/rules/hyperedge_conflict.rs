//! Universal `HyperedgeConflict` producer (SDT v2 opcode 38).
//!
//! Zero tensor-family hardcoding. Combines:
//! 1. Verified symmetry generators via `orbit_transport::discover_actions`,
//! 2. Subspace quotient orbits across `k in {1, 2, 3}` (with `k in {2, 3}` for
//!    `d_a <= 6`), accumulating general `u_S = r - (cap_S + 1) >= 0` hyperedges
//!    into a single shared pool,
//! 3. `Root::OrbitSymmetry` root reduction when symmetry compresses active `H_phi`,
//! 4. Branch-and-bound with sound hyperedge capacity propagation,
//!    `Leaf::HyperedgeCover` (`U1Clique` + general `Hyperedge` + `Singleton`),
//!    and a bounded `Leaf::CgProof` finisher (checked `i128` Chvátal–Gomory cuts).
//!
//! Every emitted `Step::HyperedgeConflict` is verified zero-trust via
//! `sudriter_cert::verify` before returning.
use super::{
    subspace_conflict::{
        SubspaceOrbit, candidate_block_maps, filter_relevant_actions, span_nonzero,
    },
    *,
};
use std::collections::{HashSet, VecDeque};
use sudriter_cert::{
    hyperedge_conflict::{
        BaseCut, CgProof, CgStep, CoverItem, MAX_AXIS_DIM, MAX_BYTES, MAX_COVER_ITEMS,
        MAX_SUBSPACES, MAX_TREE_NODES, Root, TreeNode, Witness,
    },
    image,
    inverse_triple::oriented,
    orbit_transport::Action,
    pencil_dual::{Cut, WeightedCut},
    subspace_conflict::{BlockMap, Rep, RepMeta, subspace_quotient_map, verify_subspace_closure},
};

pub const MAX_COMPACT_DIM: usize = 6;
pub const MAX_SYM_DIM: usize = 9;
const MAX_SUBSPACE_ORBITS: usize = 64;
const MAX_TREE_SEARCH_NODES: usize = 4096;
const MAX_CG_LEAF_TRIES: usize = 64;
const MAX_SIMPLEX_ITERS: usize = 1200;

pub struct HyperedgeConflict;

/// Enumerate all canonical RREF `k`-dimensional subspaces of `F2^n` directly
/// (exact bijection, zero duplicates, zero RREF calls).
fn enumerate_rref_subspaces(n: usize, k: usize, out: &mut Vec<Vec<u32>>) {
    fn rec(
        n: usize,
        k: usize,
        depth: usize,
        start: usize,
        pivs: &mut [usize; 3],
        out: &mut Vec<Vec<u32>>,
    ) {
        if depth == k {
            // For each row i, collect free bit positions strictly > pivs[i] and not in pivs[..k].
            let mut free_masks = [0u32; 3];
            let mut piv_mask = 0u32;
            for &p in &pivs[..k] {
                piv_mask |= 1u32 << p;
            }
            for i in 0..k {
                let p = pivs[i];
                let above = if n >= 32 {
                    !0u32
                } else {
                    (1u32 << n) - 1
                } & !((1u32 << (p + 1)) - 1);
                free_masks[i] = above & !piv_mask;
            }
            let counts: [usize; 3] = [
                if k > 0 { 1usize << free_masks[0].count_ones() } else { 1 },
                if k > 1 { 1usize << free_masks[1].count_ones() } else { 1 },
                if k > 2 { 1usize << free_masks[2].count_ones() } else { 1 },
            ];
            let expand = |piv: usize, fmask: u32, idx: usize| -> u32 {
                let mut row = 1u32 << piv;
                let mut m = fmask;
                let mut j = 0usize;
                while m != 0 {
                    let bit = m.trailing_zeros();
                    if ((idx >> j) & 1) != 0 {
                        row |= 1u32 << bit;
                    }
                    m &= m - 1;
                    j += 1;
                }
                row
            };
            for i0 in 0..counts[0] {
                let r0 = expand(pivs[0], free_masks[0], i0);
                if k == 1 {
                    out.push(vec![r0]);
                    continue;
                }
                for i1 in 0..counts[1] {
                    let r1 = expand(pivs[1], free_masks[1], i1);
                    if k == 2 {
                        out.push(vec![r0, r1]);
                        continue;
                    }
                    for i2 in 0..counts[2] {
                        let r2 = expand(pivs[2], free_masks[2], i2);
                        out.push(vec![r0, r1, r2]);
                    }
                }
            }
            return;
        }
        let rem = k - depth;
        for p in start..=(n - rem) {
            pivs[depth] = p;
            rec(n, k, depth + 1, p + 1, pivs, out);
        }
    }
    if k == 0 || k > 3 || k >= n || (k >= 2 && n > MAX_COMPACT_DIM) {
        return;
    }
    let mut pivs = [0usize; 3];
    rec(n, k, 0, 0, &mut pivs, out);
}

/// Partition all `k`-dim subspaces (`k in {1, 2, 3}`) on axes of dimension `n` into
/// orbits under `actions`, recording all members lying on `target_axis`.
fn decompose_subspace_orbits_k(
    t: &TensorF2,
    n: usize,
    k: usize,
    target_axis: usize,
    actions: &[Action],
    stop: &dyn Fn() -> bool,
) -> Option<Vec<SubspaceOrbit>> {
    if !(1..=3).contains(&k) || (k >= 2 && n > MAX_COMPACT_DIM) || n > MAX_AXIS_DIM {
        return None;
    }
    let mut bases = Vec::new();
    enumerate_rref_subspaces(n, k, &mut bases);
    if bases.is_empty() || stop() {
        return None;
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

    let active_axes: Vec<usize> = (0..3).filter(|&a| t.dims[a] == n).collect();
    let mut visited: HashSet<(usize, Vec<u32>)> = HashSet::with_capacity(bases.len() * active_axes.len());
    let mut queue: VecDeque<(usize, Vec<u32>)> = VecDeque::new();
    let mut orbits = Vec::new();
    let mut mapped = Vec::with_capacity(k);

    for &sa in &active_axes {
        for sb in &bases {
            if stop() {
                return None;
            }
            let start = (sa, sb.clone());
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
                    let next_b = sudriter_cert::subspace_conflict::rref_basis(n, &mapped);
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
    }
    Some(orbits)
}

fn slice_budget(b: &Budget, ms: u64) -> Budget {
    let mut s = b.clone();
    s.frontier = true;
    s.skip_rules |= 1u64 << (RuleId::HyperedgeConflict as usize);
    s.until = s.until.min(Instant::now() + Duration::from_millis(ms));
    s.nodes = s.nodes.min(50_000);
    s
}

fn try_tier0(q: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() || cap >= q.bits.len() {
        return None;
    }
    let ranks = q.ranks();
    if let Some(a) = ranks.iter().position(|&rk| rk > cap) {
        return Some(Step::Flat(a as u8));
    }
    let mut tb = b.clone();
    tb.skip_rules |= 1u64 << (RuleId::HyperedgeConflict as usize);
    fast_lower_exclude(q, cap, &tb)
}

fn try_orbit_transport(q: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() || cap >= q.bits.len() {
        return None;
    }
    let mut nb = b.clone();
    nb.frontier = false;
    nb.skip_rules |= 1u64 << (RuleId::HyperedgeConflict as usize);
    nb.skip_rules &= !(1u64 << (RuleId::OrbitTransport as usize));
    let mut node = NodeState::new(q.clone(), cap);
    if let Excluded(step) =
        dispatch(&orbit_transport::OrbitTransport, &mut node, EventMask::ROOT, &nb)
    {
        return Some(step);
    }
    None
}

fn try_rq(q: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    if b.expired() || cap >= q.bits.len() {
        return None;
    }
    let d = q.dims;
    let axis = usize::from(d[1] > d[0]);
    if d[axis] > d[2] {
        let mut order = [0, 1, 2];
        order.swap(2, axis);
        let mut child = b.clone();
        child.axes = order;
        let step = try_rq(&q.permute(order), cap, &child)?;
        return Some(Step::Swap(axis as u8, Box::new(step)));
    }
    let mut nb = b.clone();
    nb.frontier = false;
    nb.skip_rules |= 1u64 << (RuleId::HyperedgeConflict as usize);
    nb.skip_rules &= !(1u64 << (RuleId::RestrictedRQ as usize));
    let mut node = NodeState::new(q.clone(), cap);
    if let Excluded(step) =
        dispatch(&restricted_rq::RestrictedRQ, &mut node, EventMask::ROOT, &nb)
    {
        return Some(step);
    }
    None
}

/// Fast universal Mode A (`SubspaceConflict`) helper for compact `k=2` quotients
/// (`d_a <= 5`): decomposes 1D orbits, tries Tier-0 / `RQ` / `OrbitTransport` on
/// deduplicated 1D quotients, and checks for a direct `price = 0` contraction
/// clash (verified zero-trust via `sudriter_cert::verify`).
fn solve_mode_a_fast(q: &TensorF2, r: usize, b: &Budget) -> Option<Step> {
    use sudriter_cert::subspace_conflict::{
        BoundedDual, Conclusion, DualCut, Witness as ScWitness,
    };
    if r < 2 || r >= q.bits.len() || b.expired() {
        return None;
    }
    let sym_b = slice_budget(b, 40);
    let actions = orbit_transport::discover_actions(q, &sym_b);
    let mut axes: Vec<usize> = (0..3)
        .filter(|&a| (3..=5).contains(&q.dims[a]))
        .collect();
    axes.sort_by_key(|&a| q.dims[a]);

    for axis in axes {
        if b.expired() {
            return None;
        }
        let n = q.dims[axis];
        let rel_actions = filter_relevant_actions(q, n, &actions);
        let orbits = decompose_subspace_orbits_k(q, n, 1, axis, &rel_actions, &|| b.expired())?;
        if orbits.is_empty() || orbits.len() > sudriter_cert::subspace_conflict::MAX_REPS {
            continue;
        }
        let v_len = 1usize << n;
        let ot = oriented(q, axis);
        let h_ranks: Vec<usize> = (1..v_len).map(|h| rank(ot.contraction(0, h as u32))).collect();

        let mut reps: Vec<Rep> = Vec::with_capacity(orbits.len());
        let mut qs: Vec<TensorF2> = Vec::with_capacity(orbits.len());
        for orb in &orbits {
            let ra = orb.rep_axis as usize;
            let qmap = subspace_quotient_map(n, &orb.rep_basis);
            let q1 = q.map(ra, &qmap);
            let ranks = q1.ranks();
            let (fa, &flb) = ranks.iter().enumerate().max_by_key(|(_, rk)| *rk)?;
            let cap = flb.saturating_sub(1).min(r - 1);
            reps.push(Rep {
                meta: RepMeta {
                    rep_axis: orb.rep_axis,
                    basis: orb.rep_basis.clone(),
                    cap: cap as u16,
                },
                proof: Step::Flat(fa as u8),
            });
            qs.push(q1);
        }

        let check_clash = |reps: &[Rep]| -> Option<Step> {
            let mut u = vec![r; v_len];
            u[0] = 0;
            for (orb, rep) in orbits.iter().zip(reps.iter()) {
                let cap_u = r.saturating_sub(usize::from(rep.meta.cap) + 1);
                for basis in &orb.members_on_axis {
                    for x in span_nonzero(basis) {
                        u[x] = u[x].min(cap_u);
                    }
                }
            }
            for h in 1..v_len {
                let mx: usize = (1..v_len)
                    .filter(|&x| parity(h as u32, x as u32) != 0)
                    .map(|x| u[x])
                    .sum();
                if mx < h_ranks[h - 1] {
                    let step = Step::SubspaceConflict(
                        axis as u8,
                        Box::new(ScWitness {
                            actions: rel_actions.clone(),
                            reps: reps.to_vec(),
                            conclusion: Conclusion::BoundedDual(BoundedDual {
                                price: 0,
                                cuts: vec![DualCut::Pencil(WeightedCut {
                                    weight: 1,
                                    cut: Cut::Contraction { h: h as u32 },
                                })],
                            }),
                        }),
                    );
                    if sudriter_cert::verify(q, r, &step).is_ok() {
                        return Some(step);
                    }
                }
            }
            None
        };

        if let Some(step) = check_clash(&reps) {
            return Some(step);
        }

        // Lift distinct 1D quotients (deduped by exact tensor): highest contraction sum first.
        let mut csums: Vec<usize> = Vec::with_capacity(orbits.len());
        for (i, q1) in qs.iter().enumerate() {
            let ra = orbits[i].rep_axis as usize;
            let csum: usize = (1u32..(1u32 << q1.dims[ra]))
                .map(|m| rank(q1.contraction(ra, m)))
                .sum();
            csums.push(csum);
        }
        let max_csum = csums.iter().copied().max().unwrap_or(0);
        let mut order: Vec<usize> = (0..orbits.len()).collect();
        order.sort_by_key(|&i| (std::cmp::Reverse(csums[i]), orbits[i].members_on_axis.len(), i));
        let mut cache: std::collections::HashMap<([usize; 3], Vec<u32>, usize), Option<Step>> =
            std::collections::HashMap::new();

        // Pass A: Tier-0 / RQ / OrbitTransport on top-spectrum orbits at `r - 1`.
        // Pass B: Tier-0 / RQ across remaining orbits at `r - 2` (fast, avoids wasting OT budget).
        // Pass C: OrbitTransport fallback on remaining orbits at `r - 1` then `r - 2`.
        for pass in 0..3 {
            for &i in &order {
                if b.expired() {
                    return None;
                }
                let q1 = &qs[i];
                let old_cap = usize::from(reps[i].meta.cap);
                let target_cap = match pass {
                    0 => {
                        if csums[i] < max_csum {
                            continue;
                        }
                        r - 1
                    }
                    1 => r.saturating_sub(2),
                    _ => r - 1,
                };
                let caps: &[usize] = if pass == 2 {
                    &[r - 1, r.saturating_sub(2)]
                } else {
                    std::slice::from_ref(&target_cap)
                };
                for &tc in caps {
                    if tc <= old_cap || tc >= q1.bits.len() || b.expired() {
                        continue;
                    }
                    let ckey = (q1.dims, q1.bits.clone(), tc);
                    let res = if let Some(cached) = cache.get(&ckey) {
                        cached.clone()
                    } else {
                        let got = if pass == 0 {
                            let t0 = slice_budget(b, 15);
                            try_tier0(q1, tc, &t0)
                                .or_else(|| try_orbit_transport(q1, tc, &slice_budget(b, 80)))
                                .or_else(|| try_rq(q1, tc, &slice_budget(b, 60)))
                        } else if pass == 1 {
                            let t0 = slice_budget(b, 10);
                            try_tier0(q1, tc, &t0)
                                .or_else(|| try_rq(q1, tc, &slice_budget(b, 80)))
                        } else {
                            try_orbit_transport(q1, tc, &slice_budget(b, 120))
                        };
                        if got.is_some() || pass == 2 {
                            cache.insert(ckey, got.clone());
                        }
                        got
                    };
                    if let Some(proof) = res
                        && sudriter_cert::verify(q1, tc, &proof).is_ok()
                    {
                        reps[i].meta.cap = tc as u16;
                        reps[i].proof = proof;
                        if let Some(step) = check_clash(&reps) {
                            return Some(step);
                        }
                        break;
                    }
                }
            }
        }
    }
    None
}

fn try_rep_at_cap(
    q: &TensorF2,
    cap: usize,
    b: &Budget,
    allow_nested_subspace: bool,
    fast_only: bool,
) -> Option<Step> {
    if b.expired() || cap >= q.bits.len() {
        return None;
    }
    let t0_b = slice_budget(b, if fast_only { 20 } else { 60 });
    if let Some(step) = try_tier0(q, cap, &t0_b) {
        return Some(step);
    }
    let ot_ms = if allow_nested_subspace {
        if fast_only { 50 } else { 150 }
    } else if fast_only {
        650
    } else {
        1500
    };
    let mut ot_b = b.clone();
    ot_b.until = ot_b.until.min(Instant::now() + Duration::from_millis(ot_ms));
    ot_b.skip_rules |= 1u64 << (RuleId::HyperedgeConflict as usize);
    if let Some(step) = try_orbit_transport(q, cap, &ot_b) {
        return Some(step);
    }
    if allow_nested_subspace && cap >= 2 && !b.expired() && q.dims.iter().any(|&d| (3..=5).contains(&d)) {
        let mut sb = b.clone();
        sb.frontier = false;
        sb.skip_rules |= 1u64 << (RuleId::HyperedgeConflict as usize);
        sb.skip_rules &= !(1u64 << (RuleId::SubspaceConflict as usize));
        let rem = sb.until.saturating_duration_since(Instant::now());
        let mut fast_sb = sb.clone();
        fast_sb.until = fast_sb.until.min(
            Instant::now() + (rem / 2).min(Duration::from_millis(550)).max(Duration::from_millis(200)),
        );
        if let Some(step) = solve_mode_a_fast(q, cap, &fast_sb) {
            return Some(step);
        }
        if !sb.expired() {
            if let Some(step) = subspace_conflict::search(q, cap, &sb) {
                return Some(step);
            }
        }
    }
    None
}

struct SubInfo {
    span: Vec<usize>,
    span_h: Vec<usize>,
    l_s: usize,
    u_s: u16,
}

struct PoolTables {
    subs: Vec<SubInfo>,
    u_cap: Vec<u16>,
    inc_sub: Vec<Vec<usize>>,
    inc_unit: Vec<Vec<usize>>,
    adj: Vec<Vec<usize>>,
}

impl PoolTables {
    fn build(
        v_len: usize,
        r: usize,
        in_h: &[bool],
        subspaces: &[(Vec<u32>, usize)],
    ) -> Self {
        let mut u_cap = vec![r as u16; v_len];
        u_cap[0] = 0;
        let mut subs = Vec::with_capacity(subspaces.len());
        let mut inc_sub = vec![Vec::new(); v_len];
        let mut inc_unit = vec![Vec::new(); v_len];
        let mut adj_sets: Vec<HashSet<usize>> = vec![HashSet::new(); v_len];

        for (j, (basis, l_s)) in subspaces.iter().enumerate() {
            let sp = span_nonzero(basis);
            let u_s = r.saturating_sub(*l_s) as u16;
            let mut span_h = Vec::new();
            for &x in &sp {
                u_cap[x] = u_cap[x].min(u_s);
                inc_sub[x].push(j);
                if in_h[x] {
                    span_h.push(x);
                }
            }
            if u_s <= 1 {
                for &x in &sp {
                    inc_unit[x].push(j);
                }
                for i in 0..span_h.len() {
                    for k in (i + 1)..span_h.len() {
                        adj_sets[span_h[i]].insert(span_h[k]);
                        adj_sets[span_h[k]].insert(span_h[i]);
                    }
                }
            }
            subs.push(SubInfo {
                span: sp,
                span_h,
                l_s: *l_s,
                u_s,
            });
        }
        let adj = adj_sets
            .into_iter()
            .map(|s| {
                let mut v: Vec<usize> = s.into_iter().collect();
                v.sort_unstable();
                v
            })
            .collect();
        Self {
            subs,
            u_cap,
            inc_sub,
            inc_unit,
            adj,
        }
    }
}

fn propagate(
    lo: &[u16],
    hi: &mut [u16],
    sub_lo: &[usize],
    pool: &PoolTables,
    undo: &mut Vec<(usize, u16)>,
) {
    for (j, sub) in pool.subs.iter().enumerate() {
        let u_j = usize::from(sub.u_s);
        if sub_lo[j] > u_j {
            continue;
        }
        let rem_j = (u_j - sub_lo[j]) as u16;
        for &x in &sub.span {
            let bound = lo[x].saturating_add(rem_j);
            if bound < hi[x] {
                undo.push((x, hi[x]));
                hi[x] = bound;
            }
        }
    }
}

fn is_box_infeasible(
    r: usize,
    lo: &[u16],
    hi: &[u16],
    lo_sum: usize,
    sub_lo: &[usize],
    pool: &PoolTables,
) -> bool {
    if lo_sum > r {
        return true;
    }
    if (1..lo.len()).any(|x| hi[x] < lo[x]) {
        return true;
    }
    pool.subs
        .iter()
        .enumerate()
        .any(|(j, sub)| sub_lo[j].saturating_add(sub.l_s) > r)
}

fn greedy_hyperedge_cover(
    rem_h: &[usize],
    exc: &[u16],
    pool: &PoolTables,
    lo: &[u16],
    hi: &[u16],
    sub_lo: &[usize],
    lo_exc: usize,
    deficit: usize,
) -> Option<Vec<CoverItem>> {
    if lo_exc >= deficit {
        return None;
    }
    if rem_h.is_empty() {
        return Some(vec![]);
    }
    let budget_rem = deficit - lo_exc;

    // Fast path: check if a single hyperedge covers all `rem_h` under `budget_rem`.
    let mut rem_flag = vec![false; lo.len()];
    for &x in rem_h {
        rem_flag[x] = true;
    }
    let mut seen_subs = HashSet::new();
    for &x in rem_h {
        for &j in &pool.inc_sub[x] {
            if !seen_subs.insert(j) {
                continue;
            }
            let sub = &pool.subs[j];
            let rem_j = usize::from(sub.u_s).saturating_sub(sub_lo[j]);
            let mut cnt = 0usize;
            let mut max_e = 0usize;
            for &y in &sub.span_h {
                if rem_flag[y] {
                    cnt += 1;
                    max_e = max_e.max(usize::from(exc[y]));
                }
            }
            if cnt == rem_h.len() && rem_j.saturating_mul(max_e) < budget_rem {
                return Some(vec![CoverItem::Hyperedge { sub_idx: j as u16 }]);
            }
        }
    }

    // Build candidate cover items: U1Cliques, active Hyperedges, and Singletons.
    struct CandItem {
        item: CoverItem,
        verts: Vec<usize>,
        ub: usize,
    }
    let mut cands: Vec<CandItem> = Vec::new();

    // 1. Greedy U1Cliques on unit-bounded active vertices with `lo[x] == 0`.
    let unit_rem: Vec<usize> = rem_h
        .iter()
        .copied()
        .filter(|&x| lo[x] == 0 && (hi[x] <= 1 || !pool.inc_unit[x].is_empty()))
        .collect();
    if !unit_rem.is_empty() {
        let mut active: HashSet<usize> = unit_rem.iter().copied().collect();
        let mut order = unit_rem.clone();
        order.sort_by(|&a, &b| {
            let da = pool.adj[a].iter().filter(|y| active.contains(y)).count();
            let db = pool.adj[b].iter().filter(|y| active.contains(y)).count();
            exc[b].cmp(&exc[a]).then(db.cmp(&da)).then(a.cmp(&b))
        });
        for v in order {
            if !active.remove(&v) {
                continue;
            }
            let mut clq = vec![v];
            let mut max_e = usize::from(exc[v]);
            let mut nbrs: Vec<usize> = pool.adj[v]
                .iter()
                .copied()
                .filter(|y| active.contains(y))
                .collect();
            while !nbrs.is_empty() {
                let nset: HashSet<usize> = nbrs.iter().copied().collect();
                nbrs.sort_by(|&a, &b| {
                    let da = pool.adj[a].iter().filter(|y| nset.contains(y)).count();
                    let db = pool.adj[b].iter().filter(|y| nset.contains(y)).count();
                    exc[b].cmp(&exc[a]).then(db.cmp(&da)).then(a.cmp(&b))
                });
                let u = nbrs.remove(0);
                active.remove(&u);
                clq.push(u);
                max_e = max_e.max(usize::from(exc[u]));
                nbrs.retain(|y| pool.adj[u].binary_search(y).is_ok());
            }
            let verts_u32: Vec<u32> = clq.iter().map(|&x| x as u32).collect();
            cands.push(CandItem {
                item: CoverItem::U1Clique { verts: verts_u32 },
                verts: clq,
                ub: max_e,
            });
        }
    }

    // 2. General Hyperedge candidates covering >= 2 active vertices with savings over singletons.
    for &j in &seen_subs {
        let sub = &pool.subs[j];
        let rem_j = usize::from(sub.u_s).saturating_sub(sub_lo[j]);
        let mut verts = Vec::new();
        let mut max_e = 0usize;
        let mut single_sum = 0usize;
        for &y in &sub.span_h {
            if rem_flag[y] {
                verts.push(y);
                max_e = max_e.max(usize::from(exc[y]));
                single_sum =
                    single_sum.saturating_add(usize::from(hi[y] - lo[y]) * usize::from(exc[y]));
            }
        }
        let ub = rem_j.saturating_mul(max_e);
        if verts.len() >= 2 && ub < single_sum {
            cands.push(CandItem {
                item: CoverItem::Hyperedge { sub_idx: j as u16 },
                verts,
                ub,
            });
        }
    }

    // 3. Singletons (always sufficient to finish covering).
    let mut uncovered: HashSet<usize> = rem_h.iter().copied().collect();
    let mut chosen: Vec<CoverItem> = Vec::new();
    let mut used_ub = 0usize;

    // Greedy weighted set cover minimizing `ub / covered_single_ub`.
    let mut cand_used = vec![false; cands.len()];
    while !uncovered.is_empty() && chosen.len() < MAX_COVER_ITEMS {
        let mut best: Option<(usize, f64)> = None;
        for (idx, c) in cands.iter().enumerate() {
            if cand_used[idx] {
                continue;
            }
            let mut gain = 0usize;
            for &y in &c.verts {
                if uncovered.contains(&y) {
                    gain = gain.saturating_add(usize::from(hi[y] - lo[y]) * usize::from(exc[y]));
                }
            }
            if gain <= c.ub {
                continue;
            }
            let ratio = c.ub as f64 / gain as f64;
            if best.is_none_or(|(_, br)| ratio < br - 1e-12) {
                best = Some((idx, ratio));
            }
        }
        let Some((idx, _)) = best else {
            break;
        };
        cand_used[idx] = true;
        let c = &cands[idx];
        for &y in &c.verts {
            uncovered.remove(&y);
        }
        used_ub = used_ub.saturating_add(c.ub);
        if used_ub >= budget_rem {
            return None;
        }
        chosen.push(c.item.clone());
    }

    // Cover any remaining singletons.
    let mut left: Vec<usize> = uncovered.into_iter().collect();
    left.sort_unstable();
    for x in left {
        used_ub = used_ub.saturating_add(usize::from(hi[x] - lo[x]) * usize::from(exc[x]));
        if used_ub >= budget_rem || chosen.len() >= MAX_COVER_ITEMS {
            return None;
        }
        chosen.push(CoverItem::Singleton { v: x as u32 });
    }
    if used_ub < budget_rem {
        Some(chosen)
    } else {
        None
    }
}

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Bounded exact `i128` Chvátal–Gomory leaf finisher.
/// Searches for a valid 1-step integer CG refutation (generalizing Opcode 36's
/// `SubDual` by allowing exact `div_euclid` floor division).
#[allow(clippy::too_many_arguments)]
fn try_cg_leaf(
    ot: &TensorF2,
    r: usize,
    phi: &BlockMap,
    exc: &[u16],
    pool: &PoolTables,
    lo: &[u16],
    hi: &[u16],
    rem_h: &[usize],
    cg_left: &mut usize,
) -> Option<CgProof> {
    if *cg_left == 0 || rem_h.len() > 24 || lo.len() > 64 {
        return None;
    }
    *cg_left -= 1;
    let v_len = lo.len();

    // Build compact base cut table: Total, Block(phi), Lo/Hi bounds, active SubspaceUbs.
    let mut base_cuts: Vec<BaseCut> = vec![
        BaseCut::Total,
        BaseCut::PencilDual(WeightedCut {
            weight: 1,
            cut: Cut::Block {
                p: phi.p,
                q: phi.q,
                phi: phi.phi.clone(),
            },
        }),
    ];
    let mut rows: Vec<(Vec<i128>, i128)> = Vec::new();
    rows.push((vec![1i128; v_len], r as i128));
    let mut block_c = vec![0i128; v_len];
    let f = sudriter_cert::pencil_dual::block_flat_rank(ot, phi.p as usize, phi.q as usize, &phi.phi)
        .ok()?;
    for (x, slot) in block_c.iter_mut().enumerate().skip(1) {
        let cost = i128::from(exc[x]) + 1;
        *slot = -cost;
    }
    let block_rhs = -(f as i128);
    rows.push((block_c, block_rhs));

    let mut active_sub_idxs = HashSet::new();
    for &x in rem_h {
        for &j in &pool.inc_sub[x] {
            active_sub_idxs.insert(j);
        }
    }
    let mut sub_list: Vec<usize> = active_sub_idxs.into_iter().collect();
    sub_list.sort_by_key(|&j| (pool.subs[j].u_s, std::cmp::Reverse(pool.subs[j].span_h.len()), j));
    sub_list.truncate(48);
    for j in sub_list {
        let mut c = vec![0i128; v_len];
        c[0] = 1;
        for &x in &pool.subs[j].span {
            c[x] = 1;
        }
        base_cuts.push(BaseCut::SubspaceUb { sub_idx: j as u16 });
        rows.push((c, i128::from(pool.subs[j].u_s)));
    }
    for x in 1..v_len {
        if exc[x] > 0 && lo[x] > 0 {
            let mut c = vec![0i128; v_len];
            c[x] = -1;
            base_cuts.push(BaseCut::Lo { v: x as u32 });
            rows.push((c, -i128::from(lo[x])));
        }
        if exc[x] > 0 && hi[x] < r as u16 {
            let mut c = vec![0i128; v_len];
            c[x] = 1;
            base_cuts.push(BaseCut::Hi { v: x as u32 });
            rows.push((c, i128::from(hi[x])));
        }
    }

    // Solve bounded dual LP: max sum (-b_i) y_i  s.t.  sum (-a_{i,x}) y_i <= 0 (x in 1..V), sum y_i <= 100.
    // Equivalently, minimize sum b_i y_i s.t. sum a_{i,x} y_i >= 0, sum y_i <= 100.
    let active_vars: Vec<usize> = (1..v_len).filter(|&x| exc[x] > 0 && hi[x] > 0).collect();
    if active_vars.is_empty() {
        return None;
    }
    let ny = rows.len();
    let nx = active_vars.len();
    // Use primal LP over residual `m_x - lo_x`: instead of Phase I, solve dual with
    // slacks: `max sum_i (-b_i) y_i` with constraint `sum_i a_{i,x} y_i >= 0` -> use
    // simple `Total + Block` shifted RHS: `row[i]` has `rhs_i = b_i`, and we minimize
    // `max sum_{x in rem_h} exc[x] * r_x` directly via dual `sum_{i>=2} load_{i,x} y_i >= exc[x]`
    // (Wait: dual feasibility is trivial by adding `Hi(x)` rows, so solve bounded primal-dual
    // using `y_0 = 1, y_1 = 1` fixed (`Total + Block` gives `-sum_{x in H} exc[x] m_x <= -(F - r)`!)
    // and maximize `sum_{k} (-rhs_k) y_k` s.t. `sum_k a_{k,x} y_k <= exc[x]`, `sum y_k <= 1000`!).
    let base_rem: Vec<usize> = (2..ny).collect();
    let n_y = base_rem.len();
    let n_rows = nx + 1;
    let n_cols = n_y;
    let stride = n_cols + 1;
    let mut tab = vec![0.0f64; (n_rows + 1) * stride];
    for (ri, &x) in active_vars.iter().enumerate() {
        let base = ri * stride;
        for (j, &row_idx) in base_rem.iter().enumerate() {
            let a = rows[row_idx].0[x];
            if a != 0 {
                tab[base + j] = a as f64;
            }
        }
        tab[base + n_cols] = f64::from(exc[x]);
    }
    let cap_base = nx * stride;
    for j in 0..n_y {
        tab[cap_base + j] = 1.0;
    }
    tab[cap_base + n_cols] = 1000.0;
    let obj_base = n_rows * stride;
    for (j, &row_idx) in base_rem.iter().enumerate() {
        // Minimize `sum_j rhs_j y_j` (since Total+Block already has rhs = r - F < 0).
        tab[obj_base + j] = rows[row_idx].1 as f64;
    }
    let mut basic: Vec<usize> = (0..n_rows).map(|i| n_cols + i).collect();
    let mut nonbasic: Vec<usize> = (0..n_cols).collect();

    for _ in 0..MAX_SIMPLEX_ITERS {
        let mut enter = None;
        let mut best_c = -1e-9;
        for k in 0..n_cols {
            if tab[obj_base + k] < best_c {
                best_c = tab[obj_base + k];
                enter = Some(k);
            }
        }
        let Some(enter) = enter else {
            break;
        };
        let mut leave = None;
        let mut best_ratio = f64::INFINITY;
        for row in 0..n_rows {
            let a = tab[row * stride + enter];
            if a > 1e-10 {
                let ratio = tab[row * stride + n_cols] / a;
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
            let f_val = tab[rbase + enter];
            if f_val.abs() < 1e-14 {
                tab[rbase + enter] = 0.0;
                continue;
            }
            for k in 0..=n_cols {
                if k != enter {
                    tab[rbase + k] -= f_val * tab[lbase + k];
                }
            }
            tab[rbase + enter] = -f_val * inv_piv;
        }
        std::mem::swap(&mut basic[leave], &mut nonbasic[enter]);
    }

    let mut y = vec![0.0f64; n_y];
    for row in 0..n_rows {
        if basic[row] < n_y {
            y[basic[row]] = tab[row * stride + n_cols].max(0.0);
        }
    }
    let check_deps = |deps: &[(u16, u32)], divisor: u32| -> bool {
        let d = i128::from(divisor);
        let mut comb = vec![0i128; v_len];
        let mut rcomb = 0i128;
        for &(idx, lam) in deps {
            let (ref sc, sr) = rows[idx as usize];
            let l = i128::from(lam);
            for x in 0..v_len {
                if sc[x] != 0 {
                    let Some(p) = l.checked_mul(sc[x]) else {
                        return false;
                    };
                    let Some(s) = comb[x].checked_add(p) else {
                        return false;
                    };
                    comb[x] = s;
                }
            }
            let Some(rp) = l.checked_mul(sr) else {
                return false;
            };
            let Some(rs) = rcomb.checked_add(rp) else {
                return false;
            };
            rcomb = rs;
        }
        rcomb.div_euclid(d) < 0 && comb.iter().all(|&c| c.div_euclid(d) >= 0)
    };

    for scale in [1u32, 2, 4, 6, 12, 24, 60] {
        let mut deps = vec![(0u16, scale), (1u16, scale)];
        for (j, &row_idx) in base_rem.iter().enumerate() {
            if y[j] > 1e-7 {
                let wt = (y[j] * f64::from(scale)).round();
                if wt >= 1.0 && wt <= f64::from(u32::MAX / 4) {
                    deps.push((row_idx as u16, wt as u32));
                }
            }
        }
        let g = deps.iter().fold(0u32, |acc, &(_, w)| gcd_u32(acc, w));
        if g > 1 {
            for (_, w) in &mut deps {
                *w /= g;
            }
        }
        for div in [1u32, 2, 3, 4, 6] {
            if check_deps(&deps, div) {
                return Some(CgProof {
                    base_cuts,
                    steps: vec![CgStep { deps, divisor: div }],
                });
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn prove_hyperedge_tree(
    ot: &TensorF2,
    r: usize,
    phi: &BlockMap,
    h_verts: &[usize],
    exc: &[u16],
    pool: &PoolTables,
    lo: &mut [u16],
    hi: &mut [u16],
    lo_sum: &mut usize,
    sub_lo: &mut [usize],
    deficit: usize,
    nodes_left: &mut usize,
    cg_left: &mut usize,
    depth: usize,
) -> Option<Vec<TreeNode>> {
    if *nodes_left == 0 || depth > 64 {
        return None;
    }
    *nodes_left -= 1;

    let mut undo = Vec::new();
    propagate(lo, hi, sub_lo, pool, &mut undo);

    let finish_undo = |hi: &mut [u16], undo: Vec<(usize, u16)>| {
        for (x, old_hx) in undo.into_iter().rev() {
            hi[x] = old_hx;
        }
    };

    if is_box_infeasible(r, lo, hi, *lo_sum, sub_lo, pool) {
        finish_undo(hi, undo);
        return Some(vec![TreeNode::Infeasible]);
    }

    let mut lo_exc = 0usize;
    let mut rem_h = Vec::new();
    for &x in h_verts {
        if lo[x] > 0 {
            lo_exc = lo_exc.saturating_add(usize::from(lo[x]) * usize::from(exc[x]));
        }
        if hi[x] > lo[x] {
            rem_h.push(x);
        }
    }

    if let Some(items) =
        greedy_hyperedge_cover(&rem_h, exc, pool, lo, hi, sub_lo, lo_exc, deficit)
    {
        finish_undo(hi, undo);
        return Some(vec![TreeNode::HyperedgeCover { items }]);
    }

    // Try a bounded Chvátal–Gomory cut leaf when HyperedgeCover stalls on a small residual set.
    if rem_h.len() <= 16
        && let Some(cg) = try_cg_leaf(ot, r, phi, exc, pool, lo, hi, &rem_h, cg_left)
    {
        finish_undo(hi, undo);
        return Some(vec![TreeNode::CgProof(cg)]);
    }

    if rem_h.is_empty() {
        finish_undo(hi, undo);
        return None;
    }

    // Pick branching vertex: prefer unit-bounded vertices and vertices in tightest active hyperedges.
    let mut rem_flag = vec![false; lo.len()];
    for &x in &rem_h {
        rem_flag[x] = true;
    }
    let best_v = *rem_h.iter().max_by_key(|&&v| {
        let mut min_rem = usize::MAX;
        let mut tight_hits = 0usize;
        for &j in &pool.inc_sub[v] {
            let sub = &pool.subs[j];
            let active_in_sub = sub.span_h.iter().filter(|&&y| rem_flag[y]).count();
            if active_in_sub >= 2 {
                let rem_j = usize::from(sub.u_s).saturating_sub(sub_lo[j]);
                if rem_j < active_in_sub {
                    min_rem = min_rem.min(rem_j);
                    tight_hits += active_in_sub - rem_j;
                }
            }
        }
        let deg_u1 = pool.adj[v].iter().filter(|&&y| rem_flag[y]).count();
        (
            usize::from(!pool.inc_unit[v].is_empty()),
            std::cmp::Reverse(min_rem),
            tight_hits,
            deg_u1,
            exc[v],
            std::cmp::Reverse(v),
        )
    })?;

    let k = if lo[best_v] == 0 {
        0u16
    } else {
        lo[best_v] + (hi[best_v] - lo[best_v] - 1) / 2
    };
    let old_lo_v = lo[best_v];
    let old_hi_v = hi[best_v];

    // Check right branch (`m(v) >= k + 1`) first because it fails faster if unclosable.
    let new_lo = old_lo_v.max(k.saturating_add(1));
    let delta = usize::from(new_lo - old_lo_v);
    lo[best_v] = new_lo;
    *lo_sum += delta;
    for &j in &pool.inc_sub[best_v] {
        sub_lo[j] += delta;
    }
    let right = prove_hyperedge_tree(
        ot,
        r,
        phi,
        h_verts,
        exc,
        pool,
        lo,
        hi,
        lo_sum,
        sub_lo,
        deficit,
        nodes_left,
        cg_left,
        depth + 1,
    );
    lo[best_v] = old_lo_v;
    *lo_sum -= delta;
    for &j in &pool.inc_sub[best_v] {
        sub_lo[j] -= delta;
    }
    let Some(right) = right else {
        finish_undo(hi, undo);
        return None;
    };

    // Left branch (`m(v) <= k`).
    hi[best_v] = old_hi_v.min(k);
    let left = prove_hyperedge_tree(
        ot,
        r,
        phi,
        h_verts,
        exc,
        pool,
        lo,
        hi,
        lo_sum,
        sub_lo,
        deficit,
        nodes_left,
        cg_left,
        depth + 1,
    );
    hi[best_v] = old_hi_v;
    finish_undo(hi, undo);
    let left = left?;

    if 1 + left.len() + right.len() > MAX_TREE_NODES {
        return None;
    }
    let mut out = Vec::with_capacity(1 + left.len() + right.len());
    out.push(TreeNode::Branch { v: best_v as u32, k });
    out.extend(left);
    out.extend(right);
    Some(out)
}

/// Partition `active_h` on `axis` into orbits under `actions`, returning one
/// minimal representative per orbit.
fn orbit_reps_for_active(
    t: &TensorF2,
    axis: usize,
    n: usize,
    actions: &[Action],
    active_h: &[usize],
) -> Vec<u32> {
    if actions.is_empty() || active_h.is_empty() {
        return Vec::new();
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
    let v_len = 1usize << n;
    let words = v_len.div_ceil(64);
    let mut visited = [vec![0u64; words], vec![0u64; words], vec![0u64; words]];
    let mut queue = VecDeque::new();
    let mut reps = Vec::new();
    for &x in active_h {
        if visited[axis][x >> 6] & (1u64 << (x & 63)) != 0 {
            continue;
        }
        reps.push(x as u32);
        visited[axis][x >> 6] |= 1u64 << (x & 63);
        queue.push_back((axis, x as u32));
        while let Some((cur_a, cur_x)) = queue.pop_front() {
            for &(dst, rows) in &transitions[cur_a] {
                let nx = image(rows, cur_x) as usize;
                let bit = 1u64 << (nx & 63);
                if visited[dst][nx >> 6] & bit == 0 {
                    visited[dst][nx >> 6] |= bit;
                    queue.push_back((dst, nx as u32));
                }
            }
        }
    }
    reps
}

#[allow(clippy::too_many_arguments)]
fn try_close_witness(
    t: &TensorF2,
    ot: &TensorF2,
    axis: usize,
    r: usize,
    actions: &[Action],
    reps: &[Rep],
    phi: &BlockMap,
    deficit: usize,
    h_verts: &[usize],
    in_h: &[bool],
    exc: &[u16],
) -> Option<Step> {
    if reps.is_empty() {
        return None;
    }
    let n = ot.dims[0];
    let v_len = 1usize << n;
    let metas: Vec<RepMeta> = reps.iter().map(|rep| rep.meta.clone()).collect();
    let subspaces = verify_subspace_closure(t, axis, actions, &metas)
        .ok()
        .filter(|s| s.len() <= MAX_SUBSPACES)?;
    let pool = PoolTables::build(v_len, r, in_h, &subspaces);
    let active_h: Vec<usize> = h_verts
        .iter()
        .copied()
        .filter(|&x| pool.u_cap[x] > 0)
        .collect();

    // Try Root::OrbitSymmetry first when verified actions strictly reduce the root set.
    if !actions.is_empty() && !active_h.is_empty() {
        let v_reps = orbit_reps_for_active(t, axis, n, actions, &active_h);
        if !v_reps.is_empty() && v_reps.len() <= 4 && v_reps.len() < active_h.len() {
            let mut subtrees = Vec::with_capacity(v_reps.len());
            let mut nodes_left = MAX_TREE_SEARCH_NODES;
            let mut cg_left = MAX_CG_LEAF_TRIES;
            let mut ok = true;
            for &v_rep in &v_reps {
                let mut lo = vec![0u16; v_len];
                let mut hi = pool.u_cap.clone();
                let vi = v_rep as usize;
                lo[vi] = 1;
                let mut lo_sum = 1usize;
                let mut sub_lo = vec![0usize; pool.subs.len()];
                for &j in &pool.inc_sub[vi] {
                    sub_lo[j] = 1;
                }
                if let Some(tree) = prove_hyperedge_tree(
                    ot,
                    r,
                    phi,
                    h_verts,
                    exc,
                    &pool,
                    &mut lo,
                    &mut hi,
                    &mut lo_sum,
                    &mut sub_lo,
                    deficit,
                    &mut nodes_left,
                    &mut cg_left,
                    0,
                ) {
                    subtrees.push(tree);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && subtrees.iter().map(Vec::len).sum::<usize>() <= MAX_TREE_NODES {
                let w = Witness {
                    actions: actions.to_vec(),
                    reps: reps.to_vec(),
                    phi: phi.clone(),
                    root: Root::OrbitSymmetry { v_reps, subtrees },
                };
                if w.pack_meta().is_ok_and(|m| m.len() <= MAX_BYTES) {
                    let step = Step::HyperedgeConflict(axis as u8, Box::new(w));
                    if sudriter_cert::verify(t, r, &step).is_ok() {
                        return Some(step);
                    }
                }
            }
        }
    }

    // Fallback to Root::Plain.
    let mut lo = vec![0u16; v_len];
    let mut hi = pool.u_cap.clone();
    let mut lo_sum = 0usize;
    let mut sub_lo = vec![0usize; pool.subs.len()];
    let mut nodes_left = MAX_TREE_SEARCH_NODES;
    let mut cg_left = MAX_CG_LEAF_TRIES;
    let tree = prove_hyperedge_tree(
        ot,
        r,
        phi,
        h_verts,
        exc,
        &pool,
        &mut lo,
        &mut hi,
        &mut lo_sum,
        &mut sub_lo,
        deficit,
        &mut nodes_left,
        &mut cg_left,
        0,
    )?;
    let w = Witness {
        actions: actions.to_vec(),
        reps: reps.to_vec(),
        phi: phi.clone(),
        root: Root::Plain(tree),
    };
    if w.pack_meta().is_ok_and(|m| m.len() <= MAX_BYTES) {
        let step = Step::HyperedgeConflict(axis as u8, Box::new(w));
        if sudriter_cert::verify(t, r, &step).is_ok() {
            return Some(step);
        }
    }
    None
}

/// Greedily drop unneeded representatives from a closing `Step::HyperedgeConflict`
/// to keep certificates compact and fast to replay.
#[allow(clippy::too_many_arguments)]
fn prune_reps(
    t: &TensorF2,
    ot: &TensorF2,
    axis: usize,
    r: usize,
    actions: &[Action],
    reps: &[Rep],
    phi: &BlockMap,
    deficit: usize,
    h_verts: &[usize],
    in_h: &[bool],
    exc: &[u16],
    initial: Step,
) -> Step {
    if reps.len() <= 1 || reps.len() > 24 {
        return initial;
    }
    let mut kept: Vec<Rep> = reps.to_vec();
    let mut best = initial;
    let mut i = kept.len();
    while i > 0 {
        i -= 1;
        if kept.len() <= 1 {
            break;
        }
        let mut trial = kept.clone();
        trial.remove(i);
        if let Some(step) = try_close_witness(
            t, ot, axis, r, actions, &trial, phi, deficit, h_verts, in_h, exc,
        ) {
            kept = trial;
            best = step;
        }
    }
    best
}

/// Try proving `Exclusion(t, r)` via `HyperedgeConflict` (SDT v2 opcode 38).
pub fn search(t: &TensorF2, r: usize, b: &Budget) -> Option<Step> {
    if b.expired() || r < 2 || r >= t.bits.len() {
        return None;
    }
    let sym_b = slice_budget(b, 80);
    let actions = orbit_transport::discover_actions(t, &sym_b);
    let has_sym = !actions.is_empty();

    let mut axes: Vec<usize> = (0..3)
        .filter(|&a| {
            let n = t.dims[a];
            (4..=MAX_COMPACT_DIM).contains(&n) || ((7..=MAX_SYM_DIM).contains(&n) && has_sym)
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

        // Decompose orbits for k in {1, 2, 3} (k in {2, 3} for n <= 6).
        let dims_k: &[usize] = if (4..=MAX_COMPACT_DIM).contains(&n) {
            &[1, 2, 3]
        } else {
            &[1]
        };
        let mut orbits_by_k: Vec<(usize, Vec<SubspaceOrbit>)> = Vec::new();
        for &k in dims_k {
            if b.expired() {
                return None;
            }
            if let Some(orbs) =
                decompose_subspace_orbits_k(t, n, k, axis, &rel_actions, &|| b.expired())
                && orbs.len() <= MAX_SUBSPACE_ORBITS
            {
                orbits_by_k.push((k, orbs));
            }
        }
        if orbits_by_k.is_empty() {
            continue;
        }

        // Cache quotient tensors & proven caps across block maps on this axis.
        let mut rep_cache: std::collections::HashMap<(u8, Vec<u32>, usize), Option<Step>> =
            std::collections::HashMap::new();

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

            let mut reps: Vec<Rep> = Vec::new();
            let mut rep_slot: std::collections::HashMap<(u8, Vec<u32>), usize> =
                std::collections::HashMap::new();
            let mut u_cap = vec![r as u16; v_len];
            u_cap[0] = 0;

            // Schedule passes: fast k=1 -> fast k=2 -> fast k=3 -> full k=1,2,3.
            // All proven reps accumulate into ONE shared `reps` pool so k=2 and k=3 combine!
            for fast_only in [true, false] {
                for &(k, ref orbits) in &orbits_by_k {
                    if b.expired() {
                        return None;
                    }
                    // Score orbits by current tight `u_cap` mass inside `H_phi`.
                    let mut scored: Vec<(usize, usize, usize, usize)> = orbits
                        .iter()
                        .enumerate()
                        .filter_map(|(oid, orb)| {
                            let mut max_span_h = 0usize;
                            let mut pair_hits = 0usize;
                            let mut hit_set = HashSet::new();
                            for basis in &orb.members_on_axis {
                                let sp = span_nonzero(basis);
                                let mut cnt = 0usize;
                                for x in sp {
                                    if in_h[x] {
                                        cnt += 1;
                                        hit_set.insert(x);
                                    }
                                }
                                max_span_h = max_span_h.max(cnt);
                                if cnt >= 2 {
                                    pair_hits += cnt * (cnt - 1) / 2;
                                }
                            }
                            if max_span_h == 0 || (k == 3 && max_span_h < 3) {
                                None
                            } else {
                                Some((max_span_h, pair_hits, hit_set.len(), oid))
                            }
                        })
                        .collect();
                    // Rank orbits: for k<=2 prioritize pair_hits (covers all H_phi with u<=1);
                    // for k=3 prioritize max_span_h (4 rk2 vectors in 3D beats 3!) then pair_hits.
                    if k == 3 {
                        scored.sort_by(|a, b| {
                            b.0.cmp(&a.0)
                                .then(b.1.cmp(&a.1))
                                .then(b.2.cmp(&a.2))
                                .then(a.3.cmp(&b.3))
                        });
                    } else {
                        scored.sort_by(|a, b| {
                            b.1.cmp(&a.1)
                                .then(b.2.cmp(&a.2))
                                .then(b.0.cmp(&a.0))
                                .then(a.3.cmp(&b.3))
                        });
                    }

                    // On fast pass, limit k=3 to the highest-incidence orbits so hopeless shapes bail promptly.
                    if fast_only && k == 3 {
                        scored.truncate(8);
                    }
                    if fast_only && k == 2 && scored.len() > 16 {
                        scored.truncate(16);
                    }

                    for &(_, _, _, oid) in &scored {
                        if b.expired() || reps.len() >= sudriter_cert::hyperedge_conflict::MAX_REPS
                        {
                            break;
                        }
                        let orb = &orbits[oid];
                        let key = (orb.rep_axis, orb.rep_basis.clone());
                        let ra = orb.rep_axis as usize;
                        let qmap = subspace_quotient_map(n, &orb.rep_basis);
                        let q = t.map(ra, &qmap);

                        // Compute useful target caps for this orbit based on current `u_cap`.
                        let max_h_mass: usize = orb
                            .members_on_axis
                            .iter()
                            .map(|basis| {
                                span_nonzero(basis)
                                    .into_iter()
                                    .filter(|&x| in_h[x])
                                    .map(|x| usize::from(u_cap[x]))
                                    .sum::<usize>()
                            })
                            .max()
                            .unwrap_or(0);
                        if max_h_mass == 0 {
                            continue;
                        }

                        let targets: Vec<usize> = match k {
                            1 => {
                                if r >= 2 && fast_only && n == MAX_COMPACT_DIM && !rel_actions.is_empty() {
                                    // Fast ban check only on symmetric dim 6 before spending time on k=2,3.
                                    vec![r - 1]
                                } else if r >= 2 {
                                    vec![r - 1, r - 2]
                                } else {
                                    vec![r - 1]
                                }
                            }
                            2 => {
                                // Try u=1 (r-2) first; if we already covered every H_phi with u<=1,
                                // only spend nested SubspaceConflict time when a tighter bound can help.
                                if r >= 3 && !fast_only {
                                    vec![r - 2, r - 3]
                                } else if r >= 2 {
                                    vec![r - 2]
                                } else {
                                    vec![]
                                }
                            }
                            3 => {
                                // Minimum cap yielding u_S < max_h_mass and u_S <= deficit.
                                let min_cap = r.saturating_sub(max_h_mass.min(deficit));
                                if min_cap >= r {
                                    vec![]
                                } else if fast_only {
                                    vec![min_cap]
                                } else {
                                    (min_cap..r).collect()
                                }
                            }
                            _ => vec![],
                        };

                        let mut already_best = rep_slot
                            .get(&key)
                            .map(|&slot| usize::from(reps[slot].meta.cap));
                        let mut updated = false;
                        for cap_s in targets {
                            if cap_s >= r || cap_s >= q.bits.len() {
                                continue;
                            }
                            if already_best.is_some_and(|c| c >= cap_s) {
                                continue;
                            }
                            let ckey = (orb.rep_axis, orb.rep_basis.clone(), cap_s);
                            let proof = if let Some(cached) = rep_cache.get(&ckey) {
                                cached.clone()
                            } else {
                                let slice_ms = match (k, fast_only) {
                                    (1, true) if n == MAX_COMPACT_DIM => 40,
                                    (1, true) => 80,
                                    (1, false) => 600,
                                    (2, true) => 1400,
                                    (2, false) => 2200,
                                    (3, true) => 800,
                                    (3, false) => 1600,
                                    _ => 200,
                                };
                                let mut rb = b.clone();
                                rb.frontier = false;
                                rb.until =
                                    rb.until.min(Instant::now() + Duration::from_millis(slice_ms));
                                // Allow nested SubspaceConflict Mode A on k=2 reps (closes MM 2x3x4 d4_168 cap=17!).
                                let allow_nested = k == 2 && (q.dims[ra] <= 5);
                                let res = try_rep_at_cap(&q, cap_s, &rb, allow_nested, fast_only);
                                if res.is_some() || !fast_only {
                                    rep_cache.insert(ckey, res.clone());
                                }
                                res
                            };
                            if let Some(p) = proof
                                && sudriter_cert::verify(&q, cap_s, &p).is_ok()
                            {
                                let cap_u = r.saturating_sub(cap_s + 1) as u16;
                                let meta = RepMeta {
                                    rep_axis: orb.rep_axis,
                                    basis: orb.rep_basis.clone(),
                                    cap: cap_s as u16,
                                };
                                if let Some(&slot) = rep_slot.get(&key) {
                                    if cap_s > usize::from(reps[slot].meta.cap) {
                                        reps[slot] = Rep { meta, proof: p };
                                    }
                                } else {
                                    rep_slot.insert(key.clone(), reps.len());
                                    reps.push(Rep { meta, proof: p });
                                }
                                for basis in &orb.members_on_axis {
                                    for x in span_nonzero(basis) {
                                        u_cap[x] = u_cap[x].min(cap_u);
                                    }
                                }
                                already_best = Some(cap_s);
                                updated = true;
                                break;
                            }
                        }

                        if updated
                            && let Some(step) = try_close_witness(
                                t,
                                &ot,
                                axis,
                                r,
                                &rel_actions,
                                &reps,
                                &phi,
                                deficit,
                                &h_verts,
                                &in_h,
                                &exc,
                            )
                        {
                            return Some(prune_reps(
                                t,
                                &ot,
                                axis,
                                r,
                                &rel_actions,
                                &reps,
                                &phi,
                                deficit,
                                &h_verts,
                                &in_h,
                                &exc,
                                step,
                            ));
                        }
                        if updated && fast_only && k == 2 && h_verts.iter().all(|&x| u_cap[x] <= 1) {
                            // Quick Tier-0 sweep (<= 20ms each) on remaining k=2 orbits at `r - 3`
                            // to collect cheap Multiplicity/PencilDual hyperedges before moving to k=3.
                            if r >= 3 {
                                for &(_, _, _, oid2) in &scored {
                                    if b.expired()
                                        || reps.len() >= sudriter_cert::hyperedge_conflict::MAX_REPS
                                    {
                                        break;
                                    }
                                    let orb2 = &orbits[oid2];
                                    let key2 = (orb2.rep_axis, orb2.rep_basis.clone());
                                    if rep_slot
                                        .get(&key2)
                                        .is_some_and(|&slot| usize::from(reps[slot].meta.cap) >= r - 3)
                                    {
                                        continue;
                                    }
                                    let ra2 = orb2.rep_axis as usize;
                                    let q2 = t.map(ra2, &subspace_quotient_map(n, &orb2.rep_basis));
                                    let cap2 = r - 3;
                                    if cap2 < q2.bits.len()
                                        && let Some(p2) = try_tier0(&q2, cap2, &slice_budget(b, 20))
                                        && sudriter_cert::verify(&q2, cap2, &p2).is_ok()
                                    {
                                        let cap_u = r.saturating_sub(cap2 + 1) as u16;
                                        let meta = RepMeta {
                                            rep_axis: orb2.rep_axis,
                                            basis: orb2.rep_basis.clone(),
                                            cap: cap2 as u16,
                                        };
                                        if let Some(&slot) = rep_slot.get(&key2) {
                                            if cap2 > usize::from(reps[slot].meta.cap) {
                                                reps[slot] = Rep { meta, proof: p2 };
                                            }
                                        } else {
                                            rep_slot.insert(key2, reps.len());
                                            reps.push(Rep { meta, proof: p2 });
                                        }
                                        for basis in &orb2.members_on_axis {
                                            for x in span_nonzero(basis) {
                                                u_cap[x] = u_cap[x].min(cap_u);
                                            }
                                        }
                                    }
                                }
                                if let Some(step) = try_close_witness(
                                    t,
                                    &ot,
                                    axis,
                                    r,
                                    &rel_actions,
                                    &reps,
                                    &phi,
                                    deficit,
                                    &h_verts,
                                    &in_h,
                                    &exc,
                                ) {
                                    return Some(prune_reps(
                                        t,
                                        &ot,
                                        axis,
                                        r,
                                        &rel_actions,
                                        &reps,
                                        &phi,
                                        deficit,
                                        &h_verts,
                                        &in_h,
                                        &exc,
                                        step,
                                    ));
                                }
                            }
                            break;
                        }
                    }
                }
            }
        }
    }
    None
}

impl Rule for HyperedgeConflict {
    fn id(&self) -> RuleId {
        RuleId::HyperedgeConflict
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.cap >= 2
            && s.cap < s.tensor.bits.len()
            && s.tensor.dims.iter().any(|&n| {
                (4..=MAX_COMPACT_DIM).contains(&n)
                    || ((7..=MAX_SYM_DIM).contains(&n)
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
