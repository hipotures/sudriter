//! Universal `SimultaneousLifts` producer (SDT v2 opcode 37, Astra Rule A).
//!
//! Searches across all 6 axis permutations for masks `(L, P, Q, Z_1..Z_l)` over
//! `K = F_2[t]/(f)` (from slice kernel/image grids, rank-preserving binary
//! chords, and coordinate fallback), constructs the maximal visible common
//! kernel `Y <= ker(T_L) ∩ ker(T_P) ∩ ker(T_Q)` and lifts `T_L X_j = T_{Z_j}|_Y`,
//! and verifies every emitted `Step::SimultaneousLifts` certificate zero-trust
//! via `sudriter_cert::verify`.
use super::*;
use std::collections::BTreeMap;
use sudriter_cert::simultaneous_lifts::{
    Gf2Ext, Lift, MAX_B, MAX_LIFTS, MAX_M, Witness, apply_slice, compute_stats,
    first_irreducible_poly, lower_bound_from_stats, slice_k,
};

const MAX_SEARCH_A: usize = 10;
const MAX_FRONTIER_WALL: Duration = Duration::from_millis(1);
const PERMS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

pub struct SimultaneousLifts;

/// Canonical descending-pivot RREF basis of binary vectors (matching `bbase`).
fn bbase_desc(xs: &[u32]) -> Vec<u32> {
    let mut pivs: Vec<(usize, u32)> = Vec::new();
    for &raw in xs {
        let mut x = raw;
        while x != 0 {
            let j = 31 - x.leading_zeros() as usize;
            if let Some(pos) = pivs.iter().position(|&(p, _)| p == j) {
                x ^= pivs[pos].1;
            } else {
                let pos = pivs.partition_point(|&(p, _)| p < j);
                pivs.insert(pos, (j, x));
                break;
            }
        }
    }
    let len = pivs.len();
    for idx in 0..len {
        let (j, pj) = pivs[idx];
        for other in &mut pivs[idx + 1..] {
            if (other.1 >> j) & 1 != 0 {
                other.1 ^= pj;
            }
        }
    }
    pivs.into_iter().map(|(_, v)| v).collect()
}

fn btranspose(rows: &[u32], n: usize) -> Vec<u32> {
    let mut out = vec![0u32; n];
    for (i, &r) in rows.iter().enumerate() {
        for j in ones(r) {
            out[j] |= 1u32 << i;
        }
    }
    out
}

/// Group slices strictly by matching row-space (kernel) and image spaces.
fn grid(t: &TensorF2) -> Option<Vec<Vec<usize>>> {
    let [a, b, c] = t.dims;
    let mut kernels: BTreeMap<Vec<u32>, BTreeMap<Vec<u32>, usize>> = BTreeMap::new();
    for i in 0..a {
        let sl = &t.bits[i * b..(i + 1) * b];
        let key = bbase_desc(&btranspose(sl, c));
        let im = bbase_desc(sl);
        if key.is_empty() {
            return None;
        }
        let row = kernels.entry(key).or_default();
        if row.contains_key(&im) {
            return None;
        }
        row.insert(im, i);
    }
    let first = kernels.values().next()?;
    let images: Vec<Vec<u32>> = first.keys().cloned().collect();
    if kernels
        .values()
        .any(|g| g.len() != images.len() || images.iter().any(|im| !g.contains_key(im)))
    {
        return None;
    }
    Some(
        kernels
            .values()
            .map(|g| images.iter().map(|im| g[im]).collect())
            .collect(),
    )
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn nonzero_elem(&mut self, limit: u32) -> u32 {
        let span = u64::from(limit - 1);
        ((self.next_u64() % span) as u32) + 1
    }
}

/// Recover a quadratic parameterization from rank-preserving binary chords.
fn arcs(t: &TensorF2, k: Gf2Ext) -> Option<(Vec<u32>, Vec<u32>, Vec<u32>, Vec<Vec<u32>>)> {
    let [a, b, _] = t.dims;
    let ranks: Vec<usize> = (0..a)
        .map(|i| rank(t.bits[i * b..(i + 1) * b].iter().copied()))
        .collect();
    let &min_rk = ranks.iter().min()?;
    if min_rk == 0 {
        return None;
    }
    let low: Vec<usize> = ranks
        .iter()
        .enumerate()
        .filter(|&(_, &rk)| rk == min_rk)
        .map(|(i, _)| i)
        .collect();
    if low.len() < 3 {
        return None;
    }
    let mut is_low = vec![false; a];
    for &i in &low {
        is_low[i] = true;
    }
    let mut edges: Vec<(usize, usize, usize)> = Vec::new();
    let mut used = is_low.clone();
    let mut sum_buf = vec![0u32; b];
    for (p, &i) in low.iter().enumerate() {
        for &j in &low[p + 1..] {
            let si = &t.bits[i * b..(i + 1) * b];
            let sj = &t.bits[j * b..(j + 1) * b];
            let mut found = None;
            for c_idx in 0..a {
                if is_low[c_idx] {
                    continue;
                }
                let sc = &t.bits[c_idx * b..(c_idx + 1) * b];
                for ((dst, &x), (&y, &z)) in sum_buf.iter_mut().zip(si).zip(sj.iter().zip(sc)) {
                    *dst = x ^ y ^ z;
                }
                if rank(sum_buf.iter().copied()) == min_rk {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(c_idx);
                }
            }
            let edge_k = found?;
            if used[edge_k] {
                return None;
            }
            used[edge_k] = true;
            edges.push((i, j, edge_k));
        }
    }
    if used.iter().any(|&u| !u) {
        return None;
    }

    let curve = |vals: &[u32]| -> Vec<u32> {
        let mut r = vec![0u32; a];
        for &i in &low {
            r[i] = k.mul(vals[i], vals[i]);
        }
        for &(i, j, edge_k) in &edges {
            r[edge_k] = k.mul(vals[i], vals[j]);
        }
        r
    };
    let delta = |vals: &[u32], idx: usize| -> Vec<u32> {
        let c0 = curve(vals);
        let mut shifted = vals.to_vec();
        shifted[idx] ^= 1;
        let c1 = curve(&shifted);
        (0..a)
            .map(|m| c0[m] ^ c1[m] ^ u32::from(m == idx))
            .collect()
    };

    let mut rng = Rng(3107);
    let mut vals = vec![0u32; a];
    for _ in 0..40 {
        for &i in &low {
            vals[i] = rng.nonzero_elem(k.limit());
        }
        let l_mask = curve(&vals);
        if rank(l_mask.iter().copied()) == a {
            let p_mask = delta(&vals, low[0]);
            let mut q_mask = vec![0u32; a];
            q_mask[low[0]] = 1;
            let zs = low[1..low.len() - 1]
                .iter()
                .map(|&i| delta(&vals, i))
                .collect();
            return Some((l_mask, p_mask, q_mask, zs));
        }
    }
    None
}

type Pattern = (Vec<u32>, Vec<u32>, Vec<u32>, Vec<Vec<u32>>);

fn is_frontier_a(a: usize) -> bool {
    matches!(a, 4 | 6 | 8 | 9 | 10)
}

fn eligible_frontier_perm(dims: [usize; 3], perm: [usize; 3]) -> bool {
    let [a, b, c] = perm.map(|i| dims[i]);
    is_frontier_a(a) && b > 0 && b <= MAX_B && c > 0
}

fn eligible_frontier_shape(dims: [usize; 3]) -> bool {
    PERMS.iter().any(|&p| eligible_frontier_perm(dims, p))
}

fn patterns(
    r: &TensorF2,
    k: Gf2Ext,
    g_opt: Option<&Vec<Vec<usize>>>,
    frontier: bool,
) -> Vec<Pattern> {
    let a = r.dims[0];
    let deg = k.deg() as usize;
    let mut out = Vec::new();
    let computed_grid;
    let g_ref = if frontier {
        g_opt
    } else {
        computed_grid = grid(r).filter(|g| g[0].len() >= 2);
        computed_grid.as_ref()
    };
    if let Some(g) = g_ref {
        let n = g.len();
        let cols = g[0].len();
        let mut power_lists: Vec<Vec<usize>> = Vec::new();
        let exps: Vec<usize> = (0..n).map(|j| (1usize << j) - 1).collect();
        if n >= 3 && 2 * exps[n - 1] < deg && exps[n - 1] < deg {
            power_lists.push(exps);
        }
        if n <= deg {
            power_lists.push((0..n).collect());
        }
        for powers in power_lists {
            let ordinary = powers.iter().enumerate().all(|(i, &p)| i == p);
            let co = if ordinary {
                if n * cols > deg {
                    continue;
                }
                (0..cols).map(|j| 1u32 << (n * j)).collect::<Vec<_>>()
            } else {
                let mut rng = Rng(165);
                let mut found = None;
                for _ in 0..60 {
                    let cand: Vec<u32> = (0..cols).map(|_| rng.nonzero_elem(k.limit())).collect();
                    let span_rk = rank(
                        cand.iter()
                            .flat_map(|&x| powers.iter().map(move |&p| k.mul(1u32 << p, x))),
                    );
                    if span_rk == a {
                        found = Some(cand);
                        break;
                    }
                }
                let Some(cand) = found else {
                    continue;
                };
                cand
            };
            let mut l_mask = vec![0u32; a];
            let mut p_mask = vec![0u32; a];
            let mut q_mask = vec![0u32; a];
            let mut zs = Vec::with_capacity(n.saturating_sub(1));
            for (i, row) in g.iter().enumerate() {
                let mut z = vec![0u32; a];
                let pw = 1u32 << powers[i];
                for (j, &idx) in row.iter().enumerate() {
                    l_mask[idx] = k.mul(pw, co[j]);
                    z[idx] = co[j];
                    if j == 1 {
                        p_mask[idx] = pw;
                    }
                    if j == 2 {
                        q_mask[idx] = pw;
                    }
                }
                if i + 1 < n {
                    zs.push(z);
                }
            }
            out.push((l_mask, p_mask, q_mask, zs));
        }
    }
    if (!frontier || matches!(a, 6 | 10))
        && let Some(pat) = arcs(r, k)
    {
        out.push(pat);
    }
    if !frontier {
        let l_mask: Vec<u32> = (0..a).map(|j| 1u32 << j).collect();
        let mut p_mask = vec![0u32; a];
        p_mask[0] = 1;
        let mut q_mask = vec![0u32; a];
        q_mask[1] = 1;
        let zs: Vec<Vec<u32>> = (2..a.min(5))
            .map(|i| {
                let mut z = vec![0u32; a];
                z[i] = 1;
                z
            })
            .collect();
        out.push((l_mask, p_mask, q_mask, zs));
    }
    out
}

fn search_internal(
    t: &TensorF2,
    target_cap: Option<usize>,
    floor_lower: usize,
    b: &Budget,
) -> Option<(usize, Step)> {
    let capped;
    let b = if b.frontier {
        let mut s = b.clone();
        s.until = s.until.min(Instant::now() + MAX_FRONTIER_WALL);
        capped = s;
        &capped
    } else {
        b
    };
    let mut best_lower = floor_lower;
    let mut best_step: Option<Step> = None;
    for perm in PERMS {
        if b.expired() {
            break;
        }
        if b.frontier && !eligible_frontier_perm(t.dims, perm) {
            continue;
        }
        let r = t.permute(perm);
        let [a, dim_b, c] = r.dims;
        if !(3..=MAX_SEARCH_A).contains(&a) || dim_b == 0 || dim_b > MAX_B || c == 0 {
            continue;
        }
        // On frontier descendants, pre-check grid structure before initializing GF(2^a)
        // and only allow arcs when a in {6, 10}.
        let g_opt = if b.frontier {
            let g = grid(&r).filter(|g| g[0].len() >= 2);
            if g.is_none() && !matches!(a, 6 | 10) {
                continue;
            }
            g
        } else {
            None
        };
        let Some(poly) = first_irreducible_poly(a as u8) else {
            continue;
        };
        let Ok(k) = Gf2Ext::new(a as u8, poly) else {
            continue;
        };
        for (l_mask, p_mask, q_mask, zs) in patterns(&r, k, g_opt.as_ref(), b.frontier) {
            if b.expired() {
                break;
            }
            if rank(l_mask.iter().copied()) != a {
                continue;
            }
            let m_l = slice_k(&r, &l_mask);
            let m_p = slice_k(&r, &p_mask);
            let m_q = slice_k(&r, &q_mask);
            // Rows of ker(T_L) ∩ ker(T_P) ∩ ker(T_Q) are columns of M_L, M_P, M_Q.
            let mut eqs = Vec::with_capacity(3 * c);
            for mat in [&m_l, &m_p, &m_q] {
                for o in 0..c {
                    eqs.push((0..dim_b).map(|j| mat[j][o]).collect::<Vec<u32>>());
                }
            }
            let null = k.nullspace(&eqs, dim_b);
            if null.is_empty() {
                continue;
            }
            // Keep a maximal subset of Y with K-independent stacked slice images.
            let mut y_basis: Vec<Vec<u32>> = Vec::new();
            let mut img_pivs: Vec<(usize, Vec<u32>)> = Vec::new();
            for y in null {
                if y_basis.len() >= MAX_M {
                    break;
                }
                let mut ref_img = vec![0u32; a * c];
                for i in 0..a {
                    let row = &r.bits[i * dim_b..(i + 1) * dim_b];
                    let off = i * c;
                    for (j, &yj) in y.iter().enumerate() {
                        if yj == 0 {
                            continue;
                        }
                        for o in ones(row[j]) {
                            ref_img[off + o] ^= yj;
                        }
                    }
                }
                let prev_len = img_pivs.len();
                let mut cand = ref_img.clone();
                for (pc, pr) in &img_pivs {
                    let coeff = cand[*pc];
                    if coeff != 0 {
                        k.mac_in_place(&mut cand, coeff, pr);
                    }
                }
                if let Some(piv) = cand.iter().position(|&v| v != 0) {
                    let inv = k.inv(cand[piv]).expect("nonzero field element");
                    if inv != 1 {
                        for v in &mut cand[piv..] {
                            if *v != 0 {
                                *v = k.mul(inv, *v);
                            }
                        }
                    }
                    let pos = img_pivs.partition_point(|(pc, _)| *pc < piv);
                    img_pivs.insert(pos, (piv, cand));
                    debug_assert_eq!(img_pivs.len(), prev_len + 1);
                    y_basis.push(y);
                }
            }
            if y_basis.is_empty() {
                continue;
            }

            // Columns of M_L: M_L * x = sum_j x_j * col_j.
            let m_l_cols = m_l;
            let mut lifts: Vec<Lift> = Vec::new();
            for z in zs {
                if lifts.len() >= MAX_LIFTS || b.expired() {
                    break;
                }
                let m_z = slice_k(&r, &z);
                let mut xs = Vec::with_capacity(y_basis.len());
                let mut ok = true;
                for y in &y_basis {
                    let rhs = apply_slice(k, &m_z, y);
                    let Some(x) = k.solve(&m_l_cols, &rhs) else {
                        ok = false;
                        break;
                    };
                    xs.push(x);
                }
                if ok {
                    lifts.push(Lift { z, x: xs });
                }
            }

            let mut lens = vec![lifts.len()];
            let one = lifts.len().min(1);
            if one != lifts.len() {
                lens.push(one);
            }
            for take_l in lens {
                if b.expired() {
                    break;
                }
                let mut w = Witness {
                    perm: perm.map(|x| x as u8),
                    degree: a as u8,
                    poly,
                    masks: [l_mask.clone(), p_mask.clone(), q_mask.clone()],
                    y: y_basis.clone(),
                    lifts: lifts[..take_l].to_vec(),
                    separate: false,
                };
                let Ok(raw) = compute_stats(t, &w, false) else {
                    continue;
                };
                // Upper bound with the most favorable separation outcome skips futile work.
                let opt_lb = lower_bound_from_stats(raw.d, raw.m, raw.l, raw.g, raw.gd, true);
                if opt_lb <= best_lower {
                    continue;
                }
                if target_cap.is_some_and(|cap| opt_lb <= cap) {
                    continue;
                }
                let lb_nosep = lower_bound_from_stats(raw.d, raw.m, raw.l, raw.g, raw.gd, false);
                let (lb, use_sep) = if opt_lb > lb_nosep {
                    w.separate = true;
                    let Ok(sep_stats) = compute_stats(t, &w, false) else {
                        continue;
                    };
                    let lb_sep = lower_bound_from_stats(
                        sep_stats.d,
                        sep_stats.m,
                        sep_stats.l,
                        sep_stats.g,
                        sep_stats.gd,
                        sep_stats.sep,
                    );
                    if sep_stats.sep && lb_sep > lb_nosep {
                        (lb_sep, true)
                    } else {
                        (lb_nosep, false)
                    }
                } else {
                    (lb_nosep, false)
                };
                w.separate = use_sep;
                if lb <= best_lower {
                    continue;
                }
                if target_cap.is_some_and(|cap| lb <= cap) {
                    continue;
                }
                let step = Step::SimultaneousLifts(Box::new(w));
                if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
                    best_lower = lb;
                    best_step = Some(step);
                    if target_cap.is_some() {
                        return best_step.map(|s| (best_lower, s));
                    }
                }
            }
        }
    }
    best_step.map(|s| (best_lower, s))
}

/// Search for the strongest certified `SimultaneousLifts` lower bound strictly
/// above `floor_lower` (stopping immediately if `target_cap` is provided and beaten).
pub fn probe_lower(t: &TensorF2, floor_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    if b.frontier || b.expired() {
        return None;
    }
    search_internal(t, None, floor_lower, b)
}

impl Rule for SimultaneousLifts {
    fn id(&self) -> RuleId {
        RuleId::SimultaneousLifts
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.cap < s.tensor.bits.len()
            && s.tensor.dims.iter().any(|&n| (3..=MAX_SEARCH_A).contains(&n)))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            return app(
                e.has(EventMask::ROOT)
                    && s.cap < s.tensor.bits.len()
                    && eligible_frontier_shape(s.tensor.dims),
            );
        }
        self.probe(s, e)
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        match search_internal(s.tensor(), Some(s.cap()), 0, &b) {
            Some((lb, step)) if lb > s.cap() => Excluded(step),
            _ => Open,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontier_gate_allows_only_composite_axes_and_skips_generic_fallback() {
        let mut b = Budget::new(500_000, Duration::from_secs(5));
        b.frontier = true;
        for dims in [[4, 4, 4], [6, 6, 9], [8, 10, 12], [10, 10, 12]] {
            let node = NodeState::new(TensorF2::zero(dims), 5);
            assert_eq!(
                SimultaneousLifts.probe_with_budget(&node, EventMask::ROOT, &b),
                Applicability::Run
            );
        }
        for dims in [[3, 5, 7], [5, 7, 11], [11, 12, 13]] {
            let node = NodeState::new(TensorF2::zero(dims), 5);
            assert_eq!(
                SimultaneousLifts.probe_with_budget(&node, EventMask::ROOT, &b),
                Applicability::Skip
            );
        }
        // On a frontier call with a=4 and no grid, patterns() returns empty (no generic fallback).
        let t = TensorF2::zero([4, 4, 4]);
        let k = Gf2Ext::new(4, first_irreducible_poly(4).unwrap()).unwrap();
        assert!(patterns(&t, k, None, true).is_empty());
        assert!(!patterns(&t, k, None, false).is_empty());
    }
}
