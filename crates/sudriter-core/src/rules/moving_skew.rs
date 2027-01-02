//! Universal `MovingSkew` producer (SDT v2 opcode 41).
//!
//! Discovers polynomial annihilating curves `(a_i(t), b_j(t))` over `F_2[t]`
//! across all 6 axis permutations using:
//! 1. Matching coordinate kernel/image slice grids (`scout.py`'s `grid` — linear
//!    trajectories for `rows >= 2` and quadratic trajectories for `rows == 3`),
//!    preserving `GL(c)` invariance on the output axis.
//! 2. Bounded `GL(a) x GL(b) x GL(c)`-invariant low-rank kernel-subspace pair
//!    recovery when `a <= 10` and coordinate grid discovery did not close,
//!    handling arbitrary invertible changes of basis on all three axes.
//!
//! Every emitted `Step::MovingSkew` is verified zero-trust via
//! `sudriter_cert::verify` before returning.
use super::*;
use std::collections::BTreeMap;
use sudriter_cert::{
    moving_skew::{
        MAX_A, MAX_B, MAX_C, MAX_LIST, MIN_LIST, Witness, compute_stats, decide,
        lower_bound_from_stats,
    },
    output_transfer::{PERMS, bbase_desc, bnull_desc, btranspose},
};

const MAX_WALL: Duration = Duration::from_millis(500);
const MAX_GL_A: usize = 10;
const MAX_GL_SUB_DIM: usize = 8;
const MAX_GL_CLASSES: usize = 16;

pub struct MovingSkew;

/// Group coordinate slices strictly by matching row-space (kernel) and image spaces.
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

fn bounded_budget(b: &Budget) -> Budget {
    let remaining = b.until.saturating_duration_since(Instant::now());
    let slice = (remaining / 4).min(MAX_WALL);
    let mut sb = b.clone();
    sb.until = sb.until.min(Instant::now() + slice);
    sb
}

fn eligible_shape(dims: [usize; 3]) -> bool {
    PERMS.iter().any(|&p| {
        let [a, b, c] = p.map(|i| dims[usize::from(i)]);
        (MIN_LIST..=MAX_A).contains(&a)
            && (MIN_LIST..=MAX_B).contains(&b)
            && (MIN_LIST..=MAX_C).contains(&c)
    })
}

#[inline]
fn eval_slice(t: &TensorF2, u: u32, out: &mut [u32]) {
    let b = t.dims[1];
    out.fill(0);
    for i in ones(u) {
        let src = &t.bits[i * b..(i + 1) * b];
        for (dst, &s) in out.iter_mut().zip(src) {
            *dst ^= s;
        }
    }
}

#[inline]
fn apply_slice(sl: &[u32], v: u32) -> u32 {
    let mut acc = 0u32;
    for j in ones(v) {
        acc ^= sl[j];
    }
    acc
}

/// Solve `sum_k q_k * src[k] = target` over `F_2` for `q` as a bitmask over `0..src.len()`.
fn solve_f2_mask(src: &[u32], target: u32) -> Option<u32> {
    let m = src.len();
    let mut piv = [0u32; 32];
    let mut comb = [0u32; 32];
    for (k, &(mut v)) in src.iter().enumerate() {
        let mut c = 1u32 << k;
        while v != 0 {
            let bit = v.trailing_zeros() as usize;
            if piv[bit] == 0 {
                piv[bit] = v;
                comb[bit] = c;
                break;
            }
            v ^= piv[bit];
            c ^= comb[bit];
        }
    }
    let mut rem = target;
    let mut mask = 0u32;
    while rem != 0 {
        let bit = rem.trailing_zeros() as usize;
        if piv[bit] == 0 {
            return None;
        }
        rem ^= piv[bit];
        mask ^= comb[bit];
    }
    debug_assert!(u64::from(mask) < (1u64 << m));
    Some(mask)
}

fn try_candidate(
    t: &TensorF2,
    w: Witness,
    target_cap: Option<usize>,
    best_lower: &mut usize,
    best_step: &mut Option<Step>,
) -> bool {
    let Ok(stats) = compute_stats(t, &w) else {
        return false;
    };
    if let Some(cap) = target_cap {
        let Ok(Some(_)) = decide(&stats, cap) else {
            return false;
        };
        let step = Step::MovingSkew(Box::new(w));
        if sudriter_cert::verify(t, cap, &step).is_ok() {
            *best_lower = cap + 1;
            *best_step = Some(step);
            return true;
        }
        return false;
    }
    let Ok(lb) = lower_bound_from_stats(&stats) else {
        return false;
    };
    if lb <= *best_lower {
        return false;
    }
    let step = Step::MovingSkew(Box::new(w));
    if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
        *best_lower = lb;
        *best_step = Some(step);
    }
    false
}

/// Discover moving linear/quadratic annihilating curves from coordinate grids.
fn search_grid(
    t: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
    best_lower: &mut usize,
    best_step: &mut Option<Step>,
    sb: &Budget,
) -> bool {
    let [_, b, _] = r.dims;
    let Some(a_grid) = grid(r) else {
        return false;
    };
    let b_grid = grid(&r.permute([1, 0, 2]));
    let Some(b_grid) = b_grid else {
        return false;
    };
    let rows = a_grid.len();
    if rows < 2 || rows != b_grid.len() {
        return false;
    }
    let na = a_grid[0].len();
    let nb = b_grid[0].len();
    if na < MIN_LIST || nb < MIN_LIST {
        return false;
    }

    // Quadratic curve through 3 rows with all linear syzygies (e.g. MM 3x3x3).
    if rows == 3 && na <= MAX_LIST && 2 * nb <= MAX_LIST {
        const PERMS3: [[usize; 3]; 6] = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let a_polys: Vec<Vec<u16>> = (0..na)
            .map(|c_idx| vec![1u16 << a_grid[0][c_idx], 1u16 << a_grid[1][c_idx], 1u16 << a_grid[2][c_idx]])
            .collect();
        for p3 in PERMS3 {
            if sb.expired() {
                return false;
            }
            let c0 = &b_grid[p3[0]];
            let c1 = &b_grid[p3[1]];
            let c2 = &b_grid[p3[2]];
            let mut b_polys = Vec::with_capacity(2 * nb);
            for j in 0..nb {
                b_polys.push(vec![1u16 << c1[j], 1u16 << c0[j], 0]);
            }
            for j in 0..nb {
                b_polys.push(vec![1u16 << c2[j], 0, 1u16 << c0[j]]);
            }
            let w = Witness {
                perm,
                a_polys: a_polys.clone(),
                b_polys,
            };
            if try_candidate(t, w, target_cap, best_lower, best_step) {
                return true;
            }
        }
    }

    // Binary linear trajectory on any pair of rows with exact cancellation.
    if na <= MAX_LIST && nb <= MAX_LIST {
        for u in 0..rows {
            for v in 0..rows {
                if u == v {
                    continue;
                }
                if sb.expired() {
                    return false;
                }
                for i in 0..rows {
                    for j in 0..rows {
                        if i == j {
                            continue;
                        }
                        let ok = (0..na).all(|x_idx| {
                            let x = a_grid[u][x_idx];
                            let y = a_grid[v][x_idx];
                            (0..nb).all(|z_idx| {
                                let z = b_grid[i][z_idx];
                                let w = b_grid[j][z_idx];
                                r.bits[x * b + z] == 0
                                    && r.bits[y * b + w] == 0
                                    && r.bits[x * b + w] == r.bits[y * b + z]
                            })
                        });
                        if !ok {
                            continue;
                        }
                        let a_polys = (0..na)
                            .map(|k| vec![1u16 << a_grid[u][k], 1u16 << a_grid[v][k]])
                            .collect();
                        let b_polys = (0..nb)
                            .map(|k| vec![1u16 << b_grid[i][k], 1u16 << b_grid[j][k]])
                            .collect();
                        let w = Witness {
                            perm,
                            a_polys,
                            b_polys,
                        };
                        if try_candidate(t, w, target_cap, best_lower, best_step) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

struct KernelClass {
    u_basis: Vec<u32>,
    k_basis: Vec<u32>,
}

fn span_nonzero(basis: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(1usize << basis.len());
    out.push(0);
    for &bv in basis {
        let len = out.len();
        for idx in 0..len {
            out.push(out[idx] ^ bv);
        }
    }
    out.remove(0);
    out
}

/// Bounded `GL(a) x GL(b) x GL(c)`-invariant recovery of linear moving curves
/// from minimal-rank slice kernel subspaces (cracks arbitrarily basis-changed
/// `MM 2xnxm` tensors with `a <= 10`).
fn search_gl_subspaces(
    t: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
    best_lower: &mut usize,
    best_step: &mut Option<Step>,
    sb: &Budget,
) -> bool {
    let [a, b, c] = r.dims;
    if a > MAX_GL_A || b < 4 || a < 4 {
        return false;
    }
    let mut sl = vec![0u32; b];
    let mut prev = 0u32;
    let mut min_rk = b;
    let mut by_key: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
    let total = 1u32 << a;
    for step in 1..total {
        if step & 63 == 0 && sb.expired() {
            return false;
        }
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        let src = &r.bits[bit * b..(bit + 1) * b];
        for (dst, &s) in sl.iter_mut().zip(src) {
            *dst ^= s;
        }
        let rk = rank(sl.iter().copied());
        if rk == 0 || rk >= b || rk > min_rk {
            continue;
        }
        if rk < min_rk {
            min_rk = rk;
            by_key.clear();
        }
        if by_key.len() >= MAX_GL_CLASSES && !by_key.is_empty() {
            let key = bbase_desc(&btranspose(&sl, c));
            if let Some(vecs) = by_key.get_mut(&key) {
                vecs.push(gray);
            }
            continue;
        }
        let key = bbase_desc(&btranspose(&sl, c));
        by_key.entry(key).or_default().push(gray);
    }
    if min_rk >= b || b - min_rk < MIN_LIST || by_key.len() < 2 {
        return false;
    }
    let mut classes = Vec::new();
    for (row_key, vecs) in by_key {
        let u_basis = bbase_desc(&vecs);
        let k_basis = bnull_desc(&row_key, b);
        if (MIN_LIST..=MAX_GL_SUB_DIM).contains(&u_basis.len())
            && (MIN_LIST..=MAX_LIST).contains(&k_basis.len())
        {
            classes.push(KernelClass { u_basis, k_basis });
        }
    }
    if classes.len() < 2 {
        return false;
    }

    let mut tmp = vec![0u32; b];
    for i0 in 0..classes.len() {
        if sb.expired() {
            return false;
        }
        let c0 = &classes[i0];
        let n = c0.u_basis.len();
        let m = c0.k_basis.len();
        for i1 in (i0 + 1)..classes.len() {
            if sb.expired() {
                return false;
            }
            let c1 = &classes[i1];
            if c1.u_basis.len() != n || c1.k_basis.len() != m {
                continue;
            }
            // Quick check that subspaces are distinct (not required to span all of A/B).
            if rank(c0.u_basis.iter().chain(&c1.u_basis).copied()) < 2 * n
                || rank(c0.k_basis.iter().chain(&c1.k_basis).copied()) < 2 * m
            {
                continue;
            }
            // Index nonzero vectors of span(U_1) by their slice image in C.
            let mut u1_by_im: BTreeMap<Vec<u32>, u32> = BTreeMap::new();
            for x1 in span_nonzero(&c1.u_basis) {
                eval_slice(r, x1, &mut tmp);
                let im = bbase_desc(&tmp);
                u1_by_im.entry(im).or_insert(x1);
            }
            let mut piv_a0 = [0u32; 32];
            let mut a0 = Vec::with_capacity(n);
            let mut a1 = Vec::with_capacity(n);
            for x0 in span_nonzero(&c0.u_basis) {
                eval_slice(r, x0, &mut tmp);
                let im = bbase_desc(&tmp);
                if let Some(&x1) = u1_by_im.get(&im)
                    && sudriter_cert::insert(&mut piv_a0, x0)
                {
                    a0.push(x0);
                    a1.push(x1);
                    if a0.len() == n {
                        break;
                    }
                }
            }
            if a0.len() != n || rank(a1.iter().copied()) != n {
                continue;
            }

            // Align b0 in K_0 to b1 = K_1 via an invertible anchor pair (a0[idx], a1[idx]).
            let mut sl0 = vec![0u32; b];
            let mut sl1 = vec![0u32; b];
            let mut aligned = None;
            for idx in 0..n {
                eval_slice(r, a0[idx], &mut sl0);
                eval_slice(r, a1[idx], &mut sl1);
                let src: Vec<u32> = c0.k_basis.iter().map(|&k| apply_slice(&sl1, k)).collect();
                if rank(src.iter().copied()) != m {
                    continue;
                }
                let mut b0 = Vec::with_capacity(m);
                let mut ok = true;
                for &v1 in &c1.k_basis {
                    let target = apply_slice(&sl0, v1);
                    let Some(mask) = solve_f2_mask(&src, target) else {
                        ok = false;
                        break;
                    };
                    let mut v0 = 0u32;
                    for k_idx in ones(mask) {
                        v0 ^= c0.k_basis[k_idx];
                    }
                    b0.push(v0);
                }
                if ok && rank(b0.iter().copied()) == m {
                    aligned = Some((b0, c1.k_basis.clone()));
                    break;
                }
            }
            let Some((b0, b1)) = aligned else {
                continue;
            };

            // Verify T(a0[i], b1[j]) == T(a1[i], b0[j]) for all (i, j).
            let mut ok = true;
            for i in 0..n {
                eval_slice(r, a0[i], &mut sl0);
                eval_slice(r, a1[i], &mut sl1);
                for j in 0..m {
                    if apply_slice(&sl0, b1[j]) != apply_slice(&sl1, b0[j]) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok {
                continue;
            }
            let a_polys = (0..n).map(|i| vec![a0[i] as u16, a1[i] as u16]).collect();
            let b_polys = (0..m).map(|j| vec![b0[j] as u16, b1[j] as u16]).collect();
            let w = Witness {
                perm,
                a_polys,
                b_polys,
            };
            if try_candidate(t, w, target_cap, best_lower, best_step) {
                return true;
            }
        }
    }
    false
}

fn search_internal(
    t: &TensorF2,
    target_cap: Option<usize>,
    floor_lower: usize,
    b: &Budget,
) -> Option<(usize, Step)> {
    if b.frontier || b.expired() || !eligible_shape(t.dims) {
        return None;
    }
    let sb = bounded_budget(b);
    let mut best_lower = floor_lower;
    let mut best_step: Option<Step> = None;
    // Pass 1: fast coordinate kernel/image grid discovery across all 6 orientations.
    for perm in PERMS {
        if sb.expired() {
            break;
        }
        let [a, dim_b, c] = perm.map(|i| t.dims[usize::from(i)]);
        if !(MIN_LIST..=MAX_A).contains(&a)
            || !(MIN_LIST..=MAX_B).contains(&dim_b)
            || !(MIN_LIST..=MAX_C).contains(&c)
        {
            continue;
        }
        let r = t.permute(perm.map(usize::from));
        if search_grid(t, &r, perm, target_cap, &mut best_lower, &mut best_step, &sb) {
            return best_step.map(|s| (best_lower, s));
        }
    }
    // Pass 2: if no coordinate grid produced a witness, run GL-invariant
    // low-rank kernel-subspace recovery across eligible orientations.
    if best_step.is_none() {
        for perm in PERMS {
            if sb.expired() {
                break;
            }
            let [a, dim_b, c] = perm.map(|i| t.dims[usize::from(i)]);
            if !(MIN_LIST..=MAX_GL_A).contains(&a)
                || !(MIN_LIST..=MAX_B).contains(&dim_b)
                || !(MIN_LIST..=MAX_C).contains(&c)
            {
                continue;
            }
            let r = t.permute(perm.map(usize::from));
            if search_gl_subspaces(t, &r, perm, target_cap, &mut best_lower, &mut best_step, &sb) {
                return best_step.map(|s| (best_lower, s));
            }
        }
    }
    best_step.map(|s| (best_lower, s))
}

/// Search for the strongest certified `MovingSkew` lower bound strictly above
/// `floor_lower`. Strictly root-only (`!b.frontier`).
pub fn probe_lower(t: &TensorF2, floor_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    search_internal(t, None, floor_lower, b)
}

impl Rule for MovingSkew {
    fn id(&self) -> RuleId {
        RuleId::MovingSkew
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && s.cap < s.tensor.bits.len() && eligible_shape(s.tensor.dims))
    }

    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            return Applicability::Skip;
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
    fn frontier_gate_always_skips() {
        let mut b = Budget::new(500_000, Duration::from_secs(5));
        let t = generate::mm(2, 4, 4).unwrap();
        let node = NodeState::new(t.clone(), 25);
        assert_eq!(
            MovingSkew.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        assert_eq!(
            MovingSkew.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Skip
        );
        assert!(probe_lower(&t, 0, &b).is_none());
    }
}
