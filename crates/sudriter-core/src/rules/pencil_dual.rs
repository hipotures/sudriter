//! Universal `PencilDual` producer (SDT v2 opcode 35).
//!
//! For each eligible mode `axis` (dim `2..=6`, shortest mode first), builds a
//! deduplicated set of universal F2 cuts:
//! 1. Single contractions `M(h)`.
//! 2. 2-slice matrix pencils `(h1, h2)` using the best of the three anchors
//!    (`h1`, `h2`, `h1 ^ h2`) and `1x2`/`2x1` flattenings, keeping only cuts
//!    that strictly beat the average of their three constituent contractions.
//! 3. Coordinate factor grids `m x k` (`m * k == d_a`, row- and column-major)
//!    and Koszul exterior maps `Lambda^p -> Lambda^{p+1}` within block limits.
//!
//! Solves the dual LP `max sum D_j y_j s.t. A^T y <= 1, y >= 0` with a
//! phase-I-free simplex method, rounds `y` to minimal coprime `u32` weights,
//! and independently verifies the emitted `Step::PencilDual` certificate.
use super::*;
use sudriter_cert::{
    inverse_triple::oriented,
    pencil_dual::{
        Cut, MAX_BLOCK_DIM, MAX_BLOCK_SIZE, MAX_BYTES, MAX_CUTS, WeightedCut, Witness,
        block_flat_rank, pencil_demand,
    },
};

pub const MAX_SEARCH_DIM: usize = 6;
const MAX_SIMPLEX_ITERS: usize = 2000;
const MAX_FRONTIER_SIMPLEX_ITERS: usize = 250;
const MAX_FRONTIER_WALL: Duration = Duration::from_millis(2);

pub struct PencilDual;

#[derive(Clone)]
pub(crate) struct Candidate {
    pub(crate) demand: usize,
    pub(crate) load: Vec<u8>,
    pub(crate) cut: Cut,
}

fn invert_sq(mut a: Vec<u32>) -> Option<Vec<u32>> {
    let n = a.len();
    let mut b: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
    for col in 0..n {
        let piv = (col..n).find(|&r| (a[r] >> col) & 1 != 0)?;
        a.swap(col, piv);
        b.swap(col, piv);
        for r in 0..n {
            if r != col && (a[r] >> col) & 1 != 0 {
                a[r] ^= a[col];
                b[r] ^= b[col];
            }
        }
    }
    Some(b)
}

/// Extract projection matrices `(L, R)` such that `L * M0 * R = I_n` (`n = rk(M0)`).
/// Returns `(L, R, row_indices, col_indices)`.
fn extract_anchor(m0: &[u32]) -> Option<(Vec<u32>, Vec<u32>, Vec<usize>, Vec<usize>)> {
    let mut piv = [0u32; 32];
    let mut rows = Vec::new();
    let mut cols = Vec::new();
    for (i, &r) in m0.iter().enumerate() {
        let mut v = r;
        while v != 0 {
            let c = v.trailing_zeros() as usize;
            if piv[c] == 0 {
                piv[c] = v;
                rows.push(i);
                cols.push(c);
                break;
            }
            v ^= piv[c];
        }
    }
    if rows.is_empty() {
        return None;
    }
    let sub: Vec<u32> = rows
        .iter()
        .map(|&ri| {
            cols.iter()
                .enumerate()
                .fold(0u32, |acc, (j, &cj)| acc | (((m0[ri] >> cj) & 1) << j))
        })
        .collect();
    let inv = invert_sq(sub)?;
    let l: Vec<u32> = inv
        .iter()
        .map(|&row| ones(row).fold(0u32, |acc, idx| acc | (1u32 << rows[idx])))
        .collect();
    let r: Vec<u32> = cols.iter().map(|&c| 1u32 << c).collect();
    Some((l, r, rows, cols))
}

fn eval_pencil_anchor(m0: &[u32], m1: &[u32]) -> Option<(usize, Vec<u32>, Vec<u32>)> {
    let (l, r, _rows, _cols) = extract_anchor(m0)?;
    // Compute X = L * M1 * R directly from row masks of L and col masks of R.
    let n = l.len();
    let mut x = vec![0u32; n];
    for (i, &lrow) in l.iter().enumerate() {
        let mut lm = 0u32;
        for j in ones(lrow) {
            lm ^= m1[j];
        }
        let mut row = 0u32;
        for (k, &rcol) in r.iter().enumerate() {
            row |= parity(lm, rcol) << k;
        }
        x[i] = row;
    }
    Some((pencil_demand(&x), l, r))
}

fn block_load_vec(a: usize, p: usize, q: usize, phi: &[u32]) -> Vec<u8> {
    let n_vars = (1usize << a) - 1;
    let mut load = Vec::with_capacity(n_vars);
    let mut rows = [0u32; MAX_BLOCK_DIM];
    for x in 1..=n_vars {
        for (i, slot) in rows[..p].iter_mut().enumerate() {
            let mut rm = 0u32;
            for j in 0..q {
                rm |= parity(phi[i * q + j], x as u32) << j;
            }
            *slot = rm;
        }
        load.push(rank(rows[..p].iter().copied()) as u8);
    }
    load
}

/// Dictionary-form simplex solving:
///   maximize    sum_i rhs[i] * y[i]
///   subject to  sum_i loads[i][j] * y[i] <= 1  for j in 0..n_vars,  y[i] >= 0.
///
/// Since RHS is identically 1.0, `y = 0` is always dual-feasible (no Phase I).
fn solve_dual_lp(
    candidates: &[Candidate],
    n_vars: usize,
    max_iters: usize,
    stop: &dyn Fn() -> bool,
) -> Option<(f64, Vec<f64>)> {
    let m = n_vars;
    let n = candidates.len();
    if m == 0 || n == 0 {
        return None;
    }
    let stride = n + 1;
    let mut tab = vec![0.0f64; (m + 1) * stride];
    for j in 0..m {
        let base = j * stride;
        for (i, cand) in candidates.iter().enumerate() {
            tab[base + i] = f64::from(cand.load[j]);
        }
        tab[base + n] = 1.0;
    }
    let obj_base = m * stride;
    for (i, cand) in candidates.iter().enumerate() {
        tab[obj_base + i] = -(cand.demand as f64);
    }

    let mut basic: Vec<usize> = (0..m).map(|j| n + j).collect();
    let mut nonbasic: Vec<usize> = (0..n).collect();

    for iter in 0..max_iters {
        if iter & 63 == 0 && stop() {
            return None;
        }
        // Dantzig pricing: most negative reduced cost.
        let mut best_c = -1e-9;
        let mut enter = None;
        for k in 0..n {
            let v = tab[obj_base + k];
            if v < best_c {
                best_c = v;
                enter = Some(k);
            }
        }
        let Some(enter) = enter else {
            break;
        };
        // Ratio test with Bland-safe tie break on basic variable id.
        let mut best_ratio = f64::INFINITY;
        let mut leave = None;
        for r in 0..m {
            let base = r * stride;
            let a_re = tab[base + enter];
            if a_re > 1e-10 {
                let ratio = tab[base + n] / a_re;
                let tie = (ratio - best_ratio).abs() <= 1e-12
                    && leave.is_none_or(|lv| basic[r] < basic[lv]);
                if ratio < best_ratio - 1e-12 || tie {
                    best_ratio = ratio;
                    leave = Some(r);
                }
            }
        }
        let Some(leave) = leave else {
            return None;
        };
        let lbase = leave * stride;
        let piv = tab[lbase + enter];
        let inv_piv = 1.0 / piv;
        for k in 0..=n {
            tab[lbase + k] *= inv_piv;
        }
        tab[lbase + enter] = inv_piv;
        for r in 0..=m {
            if r == leave {
                continue;
            }
            let rbase = r * stride;
            let factor = tab[rbase + enter];
            if factor.abs() < 1e-14 {
                tab[rbase + enter] = 0.0;
                continue;
            }
            for k in 0..=n {
                if k != enter {
                    tab[rbase + k] -= factor * tab[lbase + k];
                }
            }
            tab[rbase + enter] = -factor * inv_piv;
        }
        std::mem::swap(&mut basic[leave], &mut nonbasic[enter]);
    }

    let mut y = vec![0.0f64; n];
    for r in 0..m {
        if basic[r] < n {
            y[basic[r]] = tab[r * stride + n].max(0.0);
        }
    }
    Some((tab[obj_base + n], y))
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn round_dual_to_witness(
    candidates: &[Candidate],
    n_vars: usize,
    lp_val: f64,
    y: &[f64],
) -> Option<(usize, Box<Witness>)> {
    let mut active: Vec<usize> = (0..candidates.len()).filter(|&i| y[i] > 1e-7).collect();
    if active.is_empty() {
        return None;
    }
    active.sort_unstable_by(|&a, &b| y[b].total_cmp(&y[a]));
    active.truncate(MAX_CUTS);
    let max_y = y[active[0]];
    if max_y <= 0.0 || !max_y.is_finite() {
        return None;
    }
    let target_ceil = if lp_val > 1e-7 {
        (lp_val - 1e-7).ceil() as usize
    } else {
        return None;
    };

    let mut best: Option<(usize, Vec<(usize, u32)>)> = None;
    let mut loads = vec![0u128; n_vars];

    for scale in [12.0f64, 24.0, 60.0, 120.0, 1000.0, 10_000.0, 100_000.0, 1_000_000.0] {
        let mut weights: Vec<(usize, u32)> = active
            .iter()
            .filter_map(|&idx| {
                let w = ((y[idx] / max_y) * scale).round();
                if w >= 1.0 && w <= f64::from(u32::MAX / 2) {
                    Some((idx, w as u32))
                } else {
                    None
                }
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
        loads.fill(0);
        let mut demand = 0u128;
        let mut overflow = false;
        for &(idx, w) in &weights {
            let wu = u128::from(w);
            let cand = &candidates[idx];
            match demand.checked_add(wu.saturating_mul(cand.demand as u128)) {
                Some(v) => demand = v,
                None => {
                    overflow = true;
                    break;
                }
            }
            for (l, &coeff) in loads.iter_mut().zip(&cand.load) {
                if coeff > 0 {
                    *l += wu * u128::from(coeff);
                }
            }
        }
        if overflow {
            continue;
        }
        let peak = loads.iter().copied().max().unwrap_or(0);
        if peak == 0 {
            continue;
        }
        let Ok(lb) = usize::try_from(demand.div_ceil(peak)) else {
            continue;
        };
        if best.as_ref().is_none_or(|(old, _)| lb > *old) {
            best = Some((lb, weights));
        }
        if lb >= target_ceil {
            break;
        }
    }

    let (lb, weights) = best?;
    let cuts: Vec<WeightedCut> = weights
        .into_iter()
        .map(|(idx, weight)| WeightedCut {
            weight,
            cut: candidates[idx].cut.clone(),
        })
        .collect();
    let witness = Box::new(Witness { cuts });
    if witness.payload_bytes() > MAX_BYTES {
        return None;
    }
    Some((lb, witness))
}

fn push_dedup(
    candidates: &mut Vec<Candidate>,
    seen: &mut std::collections::HashMap<Vec<u8>, usize>,
    demand: usize,
    load: Vec<u8>,
    cut: Cut,
) {
    if demand == 0 {
        return;
    }
    if let Some(&idx) = seen.get(&load) {
        if demand > candidates[idx].demand {
            candidates[idx].demand = demand;
            candidates[idx].cut = cut;
        }
    } else {
        let idx = candidates.len();
        seen.insert(load.clone(), idx);
        candidates.push(Candidate { demand, load, cut });
    }
}

pub(crate) fn collect_candidates(ot: &TensorF2, stop: &dyn Fn() -> bool) -> Option<Vec<Candidate>> {
    collect_candidates_filtered(ot, false, stop)
}

fn collect_candidates_filtered(
    ot: &TensorF2,
    skip_pencils: bool,
    stop: &dyn Fn() -> bool,
) -> Option<Vec<Candidate>> {
    let [a, b, c] = ot.dims;
    if !(2..=MAX_SEARCH_DIM).contains(&a) {
        return None;
    }
    let n_vecs = 1usize << a;

    let mut contr_mats: Vec<Vec<u32>> = Vec::with_capacity(n_vecs);
    let mut contr_rks = vec![0usize; n_vecs];
    contr_mats.push(Vec::new());
    for h in 1..n_vecs {
        if h & 31 == 0 && stop() {
            return None;
        }
        let m = ot.contraction(0, h as u32);
        contr_rks[h] = rank(m.iter().copied());
        contr_mats.push(m);
    }

    let mut candidates = Vec::new();
    let mut seen = std::collections::HashMap::new();

    // 1. Single contractions.
    for h in 1..n_vecs {
        let d = contr_rks[h];
        if d == 0 {
            continue;
        }
        let load: Vec<u8> = (1..n_vecs)
            .map(|x| parity(h as u32, x as u32) as u8)
            .collect();
        push_dedup(
            &mut candidates,
            &mut seen,
            d,
            load,
            Cut::Contraction { h: h as u32 },
        );
    }

    // 2. All 2-slice subspaces: pick best of 3 pencil anchors or 1x2 / 2x1 flattening.
    //    Keep strictly undominated cuts (2 * D > r0 + r1 + r2).
    if !skip_pencils {
        let can_flat1 = b <= MAX_BLOCK_SIZE && 2 * c <= MAX_BLOCK_SIZE;
        let can_flat2 = 2 * b <= MAX_BLOCK_SIZE && c <= MAX_BLOCK_SIZE;
        let mut flat1_buf = if can_flat1 {
            vec![0u64; b]
        } else {
            Vec::new()
        };
        for h1 in 1..n_vecs {
            if stop() {
                return None;
            }
            for h2 in (h1 + 1)..n_vecs {
                let h3 = h1 ^ h2;
                if h3 < h2 {
                    continue;
                }
                let r1 = contr_rks[h1];
                let r2 = contr_rks[h2];
                let r3 = contr_rks[h3];
                let sum_r = r1 + r2 + r3;
                let mut best_d = r1.max(r2).max(r3);
                let mut best_cut: Option<Cut> = None;

                if can_flat1 {
                    for i in 0..b {
                        flat1_buf[i] =
                            u64::from(contr_mats[h1][i]) | (u64::from(contr_mats[h2][i]) << c);
                    }
                    let f1 = sudriter_cert::wide::rank(flat1_buf.iter().map(|&v| u128::from(v)));
                    if f1 > best_d {
                        best_d = f1;
                        best_cut = Some(Cut::Block {
                            p: 1,
                            q: 2,
                            phi: vec![h1 as u32, h2 as u32],
                        });
                    }
                }
                if can_flat2 {
                    let f2 = rank(
                        contr_mats[h1]
                            .iter()
                            .copied()
                            .chain(contr_mats[h2].iter().copied()),
                    );
                    if f2 > best_d {
                        best_d = f2;
                        best_cut = Some(Cut::Block {
                            p: 2,
                            q: 1,
                            phi: vec![h1 as u32, h2 as u32],
                        });
                    }
                }

                for (u0, u1) in [(h1, h2), (h2, h1), (h3, h1)] {
                    if contr_rks[u0] == 0 {
                        continue;
                    }
                    if let Some((d, l, r)) = eval_pencil_anchor(&contr_mats[u0], &contr_mats[u1])
                        && d > best_d
                    {
                        best_d = d;
                        best_cut = Some(Cut::Pencil {
                            u0: u0 as u32,
                            u1: u1 as u32,
                            l,
                            r,
                        });
                    }
                }

                if 2 * best_d > sum_r
                    && let Some(cut) = best_cut
                {
                    let load: Vec<u8> = (1..n_vecs)
                        .map(|x| {
                            u8::from(
                                parity(h1 as u32, x as u32) != 0
                                    || parity(h2 as u32, x as u32) != 0,
                            )
                        })
                        .collect();
                    push_dedup(&mut candidates, &mut seen, best_d, load, cut);
                }
            }
        }
    }

    // 3. Coordinate factor grids m * k == a (both row-major and column-major).
    for m in 2..a {
        if a % m != 0 {
            continue;
        }
        let k = a / m;
        if m > MAX_BLOCK_DIM
            || k > MAX_BLOCK_DIM
            || m * b > MAX_BLOCK_SIZE
            || k * c > MAX_BLOCK_SIZE
        {
            continue;
        }
        for col_major in [false, true] {
            if stop() {
                return None;
            }
            let mut phi = Vec::with_capacity(m * k);
            for i in 0..m {
                for j in 0..k {
                    let bit = if col_major { j * m + i } else { i * k + j };
                    phi.push(1u32 << bit);
                }
            }
            if let Ok(d) = block_flat_rank(ot, m, k, &phi) {
                let load = block_load_vec(a, m, k, &phi);
                push_dedup(
                    &mut candidates,
                    &mut seen,
                    d,
                    load,
                    Cut::Block {
                        p: m as u8,
                        q: k as u8,
                        phi,
                    },
                );
            }
        }
    }

    // 4. Koszul exterior maps Lambda^p -> Lambda^{p+1} for a in 3..=6.
    if (3..=6).contains(&a) {
        for p_ext in 1..(a - 1) {
            if stop() {
                return None;
            }
            let rows_s: Vec<u32> = (0..n_vecs as u32)
                .filter(|s| s.count_ones() == p_ext as u32)
                .collect();
            let cols_s: Vec<u32> = (0..n_vecs as u32)
                .filter(|s| s.count_ones() == (p_ext + 1) as u32)
                .collect();
            let (p, q) = (rows_s.len(), cols_s.len());
            if p > MAX_BLOCK_DIM
                || q > MAX_BLOCK_DIM
                || p * b > MAX_BLOCK_SIZE
                || q * c > MAX_BLOCK_SIZE
            {
                continue;
            }
            let mut phi = Vec::with_capacity(p * q);
            for &rs in &rows_s {
                for &cs in &cols_s {
                    phi.push(if rs & cs == rs { cs ^ rs } else { 0 });
                }
            }
            if let Ok(d) = block_flat_rank(ot, p, q, &phi) {
                let load = block_load_vec(a, p, q, &phi);
                push_dedup(
                    &mut candidates,
                    &mut seen,
                    d,
                    load,
                    Cut::Block {
                        p: p as u8,
                        q: q as u8,
                        phi,
                    },
                );
            }
        }
    }
    Some(candidates)
}

fn solve_axis(
    t: &TensorF2,
    axis: usize,
    skip_pencils: bool,
    max_iters: usize,
    stop: &dyn Fn() -> bool,
) -> Option<(usize, Box<Witness>)> {
    let ot = oriented(t, axis);
    let a = ot.dims[0];
    let n_vars = (1usize << a) - 1;
    let candidates = collect_candidates_filtered(&ot, skip_pencils, stop)?;
    let (lp_val, y) = solve_dual_lp(&candidates, n_vars, max_iters, stop)?;
    let (lb, witness) = round_dual_to_witness(&candidates, n_vars, lp_val, &y)?;
    let step = Step::PencilDual(axis as u8, witness.clone());
    sudriter_cert::verify(t, lb - 1, &step).ok()?;
    Some((lb, witness))
}

/// Compute a certified `PencilDual` lower bound across eligible modes (shortest first).
/// When `stop_gt` is `Some(cap)`, returns immediately once a mode certifies `lb > cap`.
pub fn lower_bound_until(
    t: &TensorF2,
    stop_gt: Option<usize>,
    b: &Budget,
) -> Option<(usize, u8, Box<Witness>)> {
    let capped;
    let budget = if b.frontier {
        let mut s = b.clone();
        s.until = s.until.min(Instant::now() + MAX_FRONTIER_WALL);
        capped = s;
        &capped
    } else {
        b
    };
    let max_iters = if budget.frontier {
        MAX_FRONTIER_SIMPLEX_ITERS
    } else {
        MAX_SIMPLEX_ITERS
    };
    let mut axes = [0usize, 1, 2];
    axes.sort_by_key(|&a| t.dims[a]);
    let mut best: Option<(usize, u8, Box<Witness>)> = None;
    for a in axes {
        if !(2..=MAX_SEARCH_DIM).contains(&t.dims[a]) || budget.expired() {
            continue;
        }
        // On frontier descendants, skip expensive 2-slice pencil scans at a == 6
        // (up to 651 pencils) while keeping contractions, grids, Koszul, and a <= 5 pencils.
        let skip_pencils = budget.frontier && t.dims[a] == MAX_SEARCH_DIM;
        if let Some((lb, w)) = solve_axis(t, a, skip_pencils, max_iters, &|| budget.expired()) {
            if stop_gt.is_some_and(|cap| lb > cap) {
                return Some((lb, a as u8, w));
            }
            if best.as_ref().is_none_or(|(old, _, _)| lb > *old) {
                best = Some((lb, a as u8, w));
            }
        }
    }
    best
}

impl Rule for PencilDual {
    fn id(&self) -> RuleId {
        RuleId::PencilDual
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.tensor()
                .dims
                .iter()
                .any(|&n| (2..=MAX_SEARCH_DIM).contains(&n)))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier && s.cap() >= s.tensor.dims.into_iter().max().unwrap() + 5 {
            return Applicability::Skip;
        }
        self.probe(s, e)
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        if let Some((lb, axis, w)) = lower_bound_until(s.tensor(), Some(s.cap()), &b)
            && lb > s.cap()
        {
            return Excluded(Step::PencilDual(axis, w));
        }
        Open
    }
}
