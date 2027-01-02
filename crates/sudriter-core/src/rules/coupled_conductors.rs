//! Universal `CoupledConductors` producer (SDT v2 opcode 44).
//!
//! Strictly root-only (`!b.frontier`), tightly budgeted (`<= 400ms`), and
//! completely tensor-name / shape / MM agnostic across all 6 `S_3` axis
//! permutations and `GL(a) x GL(b) x GL(c)` basis changes:
//! 1. Discovers candidate `(P, n, t)` block-diagonal / quotient-diagonal charts
//!    from coordinate kernel/image slice grids (`a, b, c <= 32`) or bounded
//!    `GL`-invariant minimal-rank slice-class recovery (`a <= 16`).
//! 2. Canonicalizes all binary `j`-subspace restrictions (`subspace_count <= 256`),
//!    caching identical canonical child tensors so each distinct restriction is
//!    solved once using `Flat`, `MovingProducts`, `OutputTransfer` (when needed
//!    for the §3.1 point-flip), or bounded recursive `CoupledConductors`.
//! 3. Minimizes the emitted child group set greedily and self-verifies every
//!    emitted `Step::CoupledConductors` via `sudriter_cert::verify` before
//!    returning.
use super::*;
use std::collections::{BTreeMap, HashMap};
use sudriter_cert::{
    coupled_conductors::{
        ChildGroup, ChildProofSpec, MAX_CHILD_CAP, MAX_DIM, MAX_GROUPS, MAX_M, MAX_N, MAX_P,
        MAX_SUBSPACES, MAX_T, MAX_TOTAL_PROOFS, MIN_N, MIN_P, MIN_T, Witness, decide, inspect,
        restrictions_for_group, support,
    },
    moving_products::subspace_count,
    output_transfer::{PERMS, bbase_desc, bnull_desc, btranspose},
};

const MAX_WALL: Duration = Duration::from_millis(400);
const MAX_GL_A: usize = 16;
const MAX_GL_SUB_DIM: usize = 6;
const MAX_GL_CLASSES: usize = 32;
const MAX_CHILD_DEPTH: usize = 1;

pub struct CoupledConductors;

fn bounded_budget(b: &Budget) -> Budget {
    let remaining = b.until.saturating_duration_since(Instant::now());
    let slice = (remaining / 4).min(MAX_WALL);
    let mut sb = b.clone();
    sb.until = sb.until.min(Instant::now() + slice);
    sb
}

fn eligible_shape(dims: [usize; 3]) -> bool {
    let mut s = dims;
    s.sort_unstable();
    s[0] >= MIN_P * MIN_T && s[1] >= MIN_P * MIN_N && s[2] >= MIN_N * MIN_T
}

fn grid(t: &TensorF2) -> Option<Vec<Vec<usize>>> {
    let [_, b, c] = t.dims;
    let mut kernels: BTreeMap<Vec<u32>, BTreeMap<Vec<u32>, usize>> = BTreeMap::new();
    for i in 0..t.dims[0] {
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

#[derive(Clone, Eq, PartialEq, Hash)]
struct TensorKey {
    dims: [usize; 3],
    bits: Vec<u32>,
}

impl TensorKey {
    fn of(t: &TensorF2) -> Self {
        Self {
            dims: t.dims,
            bits: t.bits.clone(),
        }
    }
}

struct ProvedGroup {
    side: u8,
    j: u8,
    lower: u16,
    spec: ChildProofSpec,
    proofs: Vec<Step>,
}

fn flat_lower(t: &TensorF2) -> Option<(usize, Step)> {
    let ranks = t.ranks();
    let (axis, &lb) = ranks.iter().enumerate().max_by_key(|&(_, r)| r)?;
    if lb >= 1 && lb <= MAX_CHILD_CAP && lb - 1 < t.bits.len() {
        let step = Step::Flat(axis as u8);
        if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
            return Some((lb, step));
        }
    }
    None
}

fn solve_child_tensor(
    sample: &TensorF2,
    depth: usize,
    allow_output_transfer: bool,
    cache: &mut HashMap<TensorKey, Option<(usize, Step)>>,
    sb: &Budget,
) -> Option<(usize, Step)> {
    let key = TensorKey::of(sample);
    if !allow_output_transfer && let Some(cached) = cache.get(&key) {
        return cached.clone();
    }
    if sb.expired() {
        return None;
    }
    let mut best = flat_lower(sample);

    // Primary child prover: MovingProducts (includes MovingSkew/SkewAugmentation/SimultaneousLifts).
    if !sb.expired() {
        let floor = best.as_ref().map_or(0, |(lb, _)| *lb);
        let mut cb = sb.clone();
        cb.frontier = false;
        cb.stats = Arc::default();
        if let Some((lb, step)) = moving_products::probe_lower(sample, floor, &cb)
            && lb > floor
            && lb <= MAX_CHILD_CAP
            && lb - 1 < sample.bits.len()
            && sudriter_cert::verify(sample, lb - 1, &step).is_ok()
        {
            best = Some((lb, step));
        }
    }

    // Optional OutputTransfer when probing right-side point-flip (e.g., MM 3x3x3 -> 21, ready for 22).
    if allow_output_transfer
        && !sb.expired()
        && sample.dims.iter().all(|&d| d <= 10)
    {
        let floor = best.as_ref().map_or(0, |(lb, _)| *lb);
        let high = sample.bits.len().saturating_sub(1);
        if floor <= high {
            let mut otb = sb.clone();
            otb.frontier = false;
            otb.stats = Arc::default();
            if let Some((lb, step)) = output_transfer::probe_lower(sample, floor, high, &otb)
                && lb > floor
                && lb <= MAX_CHILD_CAP
                && lb - 1 < sample.bits.len()
                && sudriter_cert::verify(sample, lb - 1, &step).is_ok()
            {
                best = Some((lb, step));
            }
        }
    }

    // Bounded recursive CoupledConductors (for nested charts such as future chains).
    if depth > 0 && !sb.expired() {
        let floor = best.as_ref().map_or(0, |(lb, _)| *lb);
        if let Some((lb, step)) = search_internal(sample, None, floor, depth - 1, sb)
            && lb > floor
            && lb <= MAX_CHILD_CAP
            && lb - 1 < sample.bits.len()
            && sudriter_cert::verify(sample, lb - 1, &step).is_ok()
        {
            best = Some((lb, step));
        }
    }

    if !allow_output_transfer || best.is_some() {
        cache.insert(key, best.clone());
    }
    best
}

fn prove_group(
    cut: &[Vec<u32>],
    n: usize,
    t: usize,
    p_blocks: usize,
    side: u8,
    j: usize,
    depth: usize,
    allow_output_transfer: bool,
    cache: &mut HashMap<TensorKey, Option<(usize, Step)>>,
    sb: &Budget,
) -> Option<ProvedGroup> {
    let dim = if side == 0 { n } else { t };
    if j == 0 || j >= dim {
        return None;
    }
    let count = subspace_count(dim, dim - j).ok()?;
    if count > MAX_SUBSPACES {
        return None;
    }
    let restrictions = restrictions_for_group(cut, n, t, p_blocks, side, j).ok()?;
    if restrictions.is_empty() {
        return None;
    }

    // Deduplicate identical canonical restricted tensors.
    let mut unique: Vec<TensorF2> = Vec::new();
    let mut plane_to_proof: Vec<u16> = Vec::with_capacity(restrictions.len());
    for sub in &restrictions {
        if let Some(pos) = unique.iter().position(|u| u == sub) {
            plane_to_proof.push(pos as u16);
        } else {
            if unique.len() >= MAX_TOTAL_PROOFS {
                return None;
            }
            plane_to_proof.push(unique.len() as u16);
            unique.push(sub.clone());
        }
    }

    let mut min_lb = usize::MAX;
    let mut proofs = Vec::with_capacity(unique.len());
    for sub in &unique {
        let (lb, step) = solve_child_tensor(sub, depth, allow_output_transfer, cache, sb)?;
        if lb == 0 || lb > MAX_CHILD_CAP {
            return None;
        }
        min_lb = min_lb.min(lb);
        proofs.push(step);
    }
    if min_lb == usize::MAX || min_lb == 0 {
        return None;
    }

    let spec = if unique.len() == 1 {
        ChildProofSpec::Shared
    } else {
        ChildProofSpec::Explicit {
            num_proofs: unique.len() as u16,
            plane_to_proof,
        }
    };
    Some(ProvedGroup {
        side,
        j: j as u8,
        lower: min_lb as u16,
        spec,
        proofs,
    })
}

fn wire_len(step: &Step) -> usize {
    sudriter_cert::checkpoint_steps(step).map_or(usize::MAX, |b| b.len())
}

fn first_open_r(n: usize, t: usize, v: usize, start_r: i64, bounds: &BTreeMap<(u8, u8), i64>) -> Option<i64> {
    let min_base = (n * t + v * t) as i64;
    let lo = start_r.max(min_base);
    let hi = (lo + 96).min(MAX_CHILD_CAP as i64);
    for r in lo..=hi {
        if let Ok(false) = decide(n, t, v, r, bounds) {
            return Some(r);
        }
    }
    None
}

fn build_minimal_witness(
    perm: [u8; 3],
    p_blocks: usize,
    n: usize,
    t: usize,
    v: usize,
    a_masks: &[u32],
    b_masks: &[u32],
    r_target: i64,
    candidates: &[ProvedGroup],
) -> Option<Witness> {
    let mut keep: Vec<usize> = (0..candidates.len()).collect();
    let mut bounds = BTreeMap::new();
    for &idx in &keep {
        let g = &candidates[idx];
        bounds.insert((g.side, g.j), i64::from(g.lower));
    }
    if !matches!(decide(n, t, v, r_target, &bounds), Ok(true)) {
        return None;
    }

    // Greedily drop redundant child groups from largest j / side=1 first so the
    // emitted certificate is compact and fast to verify.
    for pos in (0..keep.len()).rev() {
        let removed = keep[pos];
        let g = &candidates[removed];
        bounds.remove(&(g.side, g.j));
        if matches!(decide(n, t, v, r_target, &bounds), Ok(true)) {
            keep.remove(pos);
        } else {
            bounds.insert((g.side, g.j), i64::from(g.lower));
        }
    }
    if keep.len() > MAX_GROUPS {
        return None;
    }

    let mut groups = Vec::with_capacity(keep.len());
    let mut children = Vec::new();
    for idx in keep {
        let g = &candidates[idx];
        if children.len() + g.proofs.len() > MAX_TOTAL_PROOFS {
            return None;
        }
        groups.push(ChildGroup {
            side: g.side,
            j: g.j,
            lower: g.lower,
            spec: g.spec.clone(),
        });
        children.extend(g.proofs.iter().cloned());
    }

    Some(Witness {
        perm,
        p_blocks: p_blocks as u8,
        n: n as u8,
        t: t as u8,
        a_masks: a_masks.to_vec(),
        b_masks: b_masks.to_vec(),
        groups,
        children,
    })
}

#[allow(clippy::too_many_arguments)]
fn evaluate_chart(
    t_tensor: &TensorF2,
    perm: [u8; 3],
    a_blocks: &[Vec<u32>],
    b_blocks: &[Vec<u32>],
    target_cap: Option<usize>,
    floor_lower: usize,
    depth: usize,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let p_blocks = a_blocks.len();
    if !(MIN_P..=MAX_P).contains(&p_blocks) || b_blocks.len() != p_blocks {
        return false;
    }
    let n = a_blocks[0].len();
    let t = b_blocks[0].len();
    if !(MIN_N..=MAX_N).contains(&n) || !(MIN_T..=MAX_T).contains(&t) {
        return false;
    }
    let v = p_blocks - 1;
    if v * t > MAX_M || v * t < n {
        return false;
    }
    if a_blocks.iter().any(|r| r.len() != n) || b_blocks.iter().any(|r| r.len() != t) {
        return false;
    }
    let a_masks: Vec<u32> = a_blocks.iter().flat_map(|r| r.iter().copied()).collect();
    let b_masks: Vec<u32> = b_blocks.iter().flat_map(|r| r.iter().copied()).collect();
    let Ok(info) = inspect(t_tensor, perm, p_blocks, n, t, &a_masks, &b_masks) else {
        return false;
    };

    // Fast 0-child check first.
    let empty = BTreeMap::new();
    let consider = |w: Witness, lb: usize, best: &mut Option<(usize, usize, Step)>| -> bool {
        if lb == 0 || lb <= floor_lower || lb - 1 > MAX_CHILD_CAP {
            return false;
        }
        let step = Step::CoupledConductors(Box::new(w));
        if sudriter_cert::verify(t_tensor, lb - 1, &step).is_ok() {
            let sz = wire_len(&step);
            let better = match best {
                None => true,
                Some((blb, bsz, _)) => lb > *blb || (lb == *blb && sz < *bsz),
            };
            if better {
                *best = Some((lb, sz, step));
            }
            return target_cap.is_some_and(|cap| lb > cap);
        }
        false
    };

    if let Some(cap) = target_cap {
        let r_target = (cap as i64) - info.bonus;
        if r_target <= MAX_CHILD_CAP as i64
            && matches!(decide(n, t, v, r_target, &empty), Ok(true))
        {
            if let Some(w) =
                build_minimal_witness(perm, p_blocks, n, t, v, &a_masks, &b_masks, r_target, &[])
            {
                if consider(w, cap + 1, best) {
                    return true;
                }
            }
        }
    } else if let Some(open_r) = first_open_r(n, t, v, -info.bonus, &empty) {
        let lb = (open_r + info.bonus).max(0) as usize;
        if lb > floor_lower && lb > 0 {
            let r_target = open_r - 1;
            if let Some(w) =
                build_minimal_witness(perm, p_blocks, n, t, v, &a_masks, &b_masks, r_target, &[])
            {
                consider(w, lb, best);
            }
        }
    }

    if sb.expired() {
        return false;
    }

    // Solve side=0 restrictions first (covers all 6 pure bounds without side=1 overhead).
    let mut cache: HashMap<TensorKey, Option<(usize, Step)>> = HashMap::new();
    let mut groups: Vec<ProvedGroup> = Vec::new();
    let mut bounds: BTreeMap<(u8, u8), i64> = BTreeMap::new();

    for j in 1..n {
        if sb.expired() {
            break;
        }
        if let Some(g) = prove_group(&info.cut, n, t, p_blocks, 0, j, depth, false, &mut cache, sb)
        {
            bounds.insert((g.side, g.j), i64::from(g.lower));
            groups.push(g);
            if let Some(cap) = target_cap {
                let r_target = (cap as i64) - info.bonus;
                if matches!(decide(n, t, v, r_target, &bounds), Ok(true)) {
                    if let Some(w) = build_minimal_witness(
                        perm, p_blocks, n, t, v, &a_masks, &b_masks, r_target, &groups,
                    ) && consider(w, cap + 1, best)
                    {
                        return true;
                    }
                }
            }
        }
    }

    // Check side=1, j=1 whenever the §3.1 point-flip condition (B[(0,1)] == v) might trigger.
    if !sb.expired() {
        let probe_r = target_cap
            .map(|cap| (cap as i64) - info.bonus)
            .or_else(|| first_open_r(n, t, v, (n * t + v * t) as i64, &bounds));
        let need_right_flip = probe_r.is_some_and(|r| {
            let (costs, j_star) = support(n as i64, t as i64, v as i64, r, &bounds);
            j_star == 0 && costs.get(&(0, 1)).copied() == Some(v as i64)
        });
        if need_right_flip
            && let Some(g) =
                prove_group(&info.cut, n, t, p_blocks, 1, 1, depth, true, &mut cache, sb)
        {
            bounds.insert((g.side, g.j), i64::from(g.lower));
            groups.push(g);
        }
    }

    if let Some(cap) = target_cap {
        let r_target = (cap as i64) - info.bonus;
        if r_target <= MAX_CHILD_CAP as i64
            && matches!(decide(n, t, v, r_target, &bounds), Ok(true))
            && let Some(w) = build_minimal_witness(
                perm, p_blocks, n, t, v, &a_masks, &b_masks, r_target, &groups,
            )
            && consider(w, cap + 1, best)
        {
            return true;
        }
    } else if !groups.is_empty()
        && let Some(open_r) = first_open_r(n, t, v, (n * t + v * t) as i64, &bounds)
    {
        let lb = (open_r + info.bonus).max(0) as usize;
        if lb > floor_lower && lb > 0 {
            let r_target = open_r - 1;
            if let Some(w) = build_minimal_witness(
                perm, p_blocks, n, t, v, &a_masks, &b_masks, r_target, &groups,
            ) {
                consider(w, lb, best);
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn search_grid(
    t_tensor: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
    floor_lower: usize,
    depth: usize,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let [_, b, _] = r.dims;
    let Some(a_grid) = grid(r) else {
        return false;
    };
    let Some(b_grid) = grid(&r.permute([1, 0, 2])) else {
        return false;
    };
    let p_blocks = a_grid.len();
    if !(MIN_P..=MAX_P).contains(&p_blocks) || b_grid.len() != p_blocks {
        return false;
    }
    let n = a_grid[0].len();
    let t = b_grid[0].len();
    if !(MIN_N..=MAX_N).contains(&n) || !(MIN_T..=MAX_T).contains(&t) {
        return false;
    }
    let v = p_blocks - 1;
    if v * t > MAX_M || v * t < n {
        return false;
    }

    let mut b_ordered: Vec<Vec<usize>> = Vec::with_capacity(p_blocks);
    let mut used = vec![false; p_blocks];
    for left in &a_grid {
        let mut matched = None;
        for (j, right) in b_grid.iter().enumerate() {
            let nonzero = left
                .iter()
                .any(|&x| right.iter().any(|&y| r.bits[x * b + y] != 0));
            if nonzero {
                if matched.is_some() || used[j] {
                    return false;
                }
                matched = Some(j);
            }
        }
        let Some(j) = matched else {
            return false;
        };
        used[j] = true;
        b_ordered.push(b_grid[j].clone());
    }
    let a_blocks: Vec<Vec<u32>> = a_grid
        .iter()
        .map(|row| row.iter().map(|&x| 1u32 << x).collect())
        .collect();
    let b_blocks: Vec<Vec<u32>> = b_ordered
        .iter()
        .map(|row| row.iter().map(|&y| 1u32 << y).collect())
        .collect();

    evaluate_chart(
        t_tensor,
        perm,
        &a_blocks,
        &b_blocks,
        target_cap,
        floor_lower,
        depth,
        best,
        sb,
    )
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

#[inline]
fn rank_at_most(sl: &[u32], limit: usize) -> Option<usize> {
    let mut piv = [0u32; 32];
    let mut r = 0usize;
    for &(mut x) in sl {
        while x != 0 {
            let bit = x.trailing_zeros() as usize;
            if piv[bit] == 0 {
                r += 1;
                if r > limit {
                    return None;
                }
                piv[bit] = x;
                break;
            }
            x ^= piv[bit];
        }
    }
    Some(r)
}

fn solve_f2_mask(src: &[u32], target: u32) -> Option<u32> {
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
    Some(mask)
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

struct GlClass {
    u_basis: Vec<u32>,
    row_key: Vec<u32>,
}

/// Bounded `GL(a) x GL(b) x GL(c)`-invariant recovery of matched P-block charts
/// from minimal-rank slice classes (handles arbitrary dense invertible basis
/// changes on e.g. `MM 3x4x4`, `MM 3x4x5`, `MM 3x4x6`, `MM 3x5x5`, `MM 4x4x4`).
#[allow(clippy::too_many_arguments)]
fn search_gl_subspaces(
    t_tensor: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
    floor_lower: usize,
    depth: usize,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let [a, b, c] = r.dims;
    if !(MIN_P * MIN_N..=MAX_GL_A).contains(&a) || b < MIN_P * MIN_T || c < MIN_N * MIN_T {
        return false;
    }
    let mut sl = vec![0u32; b];
    let mut prev = 0u32;
    let mut min_rk = (b - 1).min(MAX_T);
    let mut by_key: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
    let total = 1u32 << a;
    for step in 1..total {
        if step & 255 == 0 && sb.expired() {
            return false;
        }
        let gray = step ^ (step >> 1);
        let bit = (gray ^ prev).trailing_zeros() as usize;
        prev = gray;
        let src = &r.bits[bit * b..(bit + 1) * b];
        for (dst, &s) in sl.iter_mut().zip(src) {
            *dst ^= s;
        }
        let Some(rk) = rank_at_most(&sl, min_rk) else {
            continue;
        };
        if rk == 0 {
            continue;
        }
        if rk < min_rk {
            min_rk = rk;
            by_key.clear();
        }
        let key = bbase_desc(&btranspose(&sl, c));
        if let Some(vecs) = by_key.get_mut(&key) {
            vecs.push(gray);
        } else if by_key.len() < MAX_GL_CLASSES {
            by_key.insert(key, vec![gray]);
        }
    }
    if min_rk < MIN_T || min_rk >= b || by_key.len() < MIN_P {
        return false;
    }

    let mut classes = Vec::with_capacity(by_key.len());
    for (row_key, vecs) in by_key {
        let u_basis = bbase_desc(&vecs);
        if (MIN_N..=MAX_GL_SUB_DIM).contains(&u_basis.len()) {
            classes.push(GlClass { u_basis, row_key });
        }
    }
    if classes.len() < MIN_P {
        return false;
    }

    let t_blk = min_rk;
    if !(MIN_T..=MAX_T).contains(&t_blk) || b % t_blk != 0 {
        return false;
    }
    let p_blocks = b / t_blk;
    if !(MIN_P..=MAX_P).contains(&p_blocks) || a % p_blocks != 0 {
        return false;
    }
    let n_blk = a / p_blocks;
    if !(MIN_N..=MAX_N).contains(&n_blk) || (p_blocks - 1) * t_blk > MAX_M || (p_blocks - 1) * t_blk < n_blk {
        return false;
    }
    let same_dim: Vec<&GlClass> = classes
        .iter()
        .filter(|cl| cl.u_basis.len() == n_blk)
        .collect();
    if same_dim.len() < p_blocks {
        return false;
    }
    let mut picked: Vec<&GlClass> = Vec::with_capacity(p_blocks);
    let mut piv = [0u32; 32];
    let mut cur_rk = 0usize;
    for cl in same_dim {
        let mut tmp_piv = piv;
        let mut next_rk = cur_rk;
        for &vec in &cl.u_basis {
            if sudriter_cert::insert(&mut tmp_piv, vec) {
                next_rk += 1;
            }
        }
        if next_rk == cur_rk + n_blk {
            piv = tmp_piv;
            cur_rk = next_rk;
            picked.push(cl);
            if picked.len() == p_blocks {
                break;
            }
        }
    }
    if picked.len() != p_blocks || cur_rk != a {
        return false;
    }

    let mut k_blocks: Vec<Vec<u32>> = Vec::with_capacity(p_blocks);
    for idx in 0..p_blocks {
        let mut constraints: Vec<u32> = Vec::new();
        for (other, cl) in picked.iter().enumerate() {
            if other != idx {
                constraints.extend_from_slice(&cl.row_key);
            }
        }
        let basis = bnull_desc(&constraints, b);
        if basis.len() != t_blk {
            return false;
        }
        k_blocks.push(basis);
    }
    if rank(k_blocks.iter().flat_map(|kb| kb.iter().copied())) != b {
        return false;
    }

    let mut tmp = vec![0u32; b];
    let mut maps_by_im: Vec<BTreeMap<Vec<u32>, u32>> = Vec::with_capacity(p_blocks);
    for cl in &picked {
        let mut m: BTreeMap<Vec<u32>, u32> = BTreeMap::new();
        for x in span_nonzero(&cl.u_basis) {
            eval_slice(r, x, &mut tmp);
            m.entry(bbase_desc(&tmp)).or_insert(x);
        }
        maps_by_im.push(m);
    }
    let mut a_blocks: Vec<Vec<u32>> = (0..p_blocks).map(|_| Vec::with_capacity(n_blk)).collect();
    let mut piv_a0 = [0u32; 32];
    for x0 in span_nonzero(&picked[0].u_basis) {
        eval_slice(r, x0, &mut tmp);
        let im = bbase_desc(&tmp);
        if !maps_by_im[1..].iter().all(|mp| mp.contains_key(&im)) {
            continue;
        }
        if sudriter_cert::insert(&mut piv_a0, x0) {
            a_blocks[0].push(x0);
            for (r_idx, mp) in maps_by_im[1..].iter().enumerate() {
                a_blocks[r_idx + 1].push(mp[&im]);
            }
            if a_blocks[0].len() == n_blk {
                break;
            }
        }
    }
    if a_blocks
        .iter()
        .any(|ab| ab.len() != n_blk || rank(ab.iter().copied()) != n_blk)
    {
        return false;
    }

    let b0 = k_blocks[0].clone();
    let mut b_blocks: Vec<Vec<u32>> = Vec::with_capacity(p_blocks);
    b_blocks.push(b0.clone());
    let mut sl0 = vec![0u32; b];
    let mut slr = vec![0u32; b];
    eval_slice(r, a_blocks[0][0], &mut sl0);
    let mut src = Vec::with_capacity(t_blk);
    for r_idx in 1..p_blocks {
        eval_slice(r, a_blocks[r_idx][0], &mut slr);
        src.clear();
        for &k in &k_blocks[r_idx] {
            src.push(apply_slice(&slr, k));
        }
        if rank(src.iter().copied()) != t_blk {
            return false;
        }
        let mut br = Vec::with_capacity(t_blk);
        for &v0 in &b0 {
            let Some(mask) = solve_f2_mask(&src, apply_slice(&sl0, v0)) else {
                return false;
            };
            let mut vr = 0u32;
            for ki in ones(mask) {
                vr ^= k_blocks[r_idx][ki];
            }
            br.push(vr);
        }
        if rank(br.iter().copied()) != t_blk {
            return false;
        }
        b_blocks.push(br);
    }

    evaluate_chart(
        t_tensor,
        perm,
        &a_blocks,
        &b_blocks,
        target_cap,
        floor_lower,
        depth,
        best,
        sb,
    )
}

fn search_internal(
    t: &TensorF2,
    target_cap: Option<usize>,
    floor_lower: usize,
    depth: usize,
    b: &Budget,
) -> Option<(usize, Step)> {
    if b.frontier || b.expired() || !eligible_shape(t.dims) {
        return None;
    }
    let sb = bounded_budget(b);
    let mut best: Option<(usize, usize, Step)> = None;

    // Pass 1: fast coordinate kernel/image grid discovery across all 6 orientations.
    for perm in PERMS {
        if sb.expired() {
            break;
        }
        let [a, dim_b, c] = perm.map(|i| t.dims[usize::from(i)]);
        if !(MIN_P * MIN_N..=MAX_DIM).contains(&a)
            || !(MIN_P * MIN_T..=MAX_DIM).contains(&dim_b)
            || !(MIN_N * MIN_T..=MAX_DIM).contains(&c)
        {
            continue;
        }
        let r = t.permute(perm.map(usize::from));
        if search_grid(t, &r, perm, target_cap, floor_lower, depth, &mut best, &sb) {
            return best.map(|(lb, _, s)| (lb, s));
        }
    }

    // Pass 2: bounded GL-invariant minimal-rank slice-class recovery (a <= 16).
    if best.is_none() || target_cap.is_some() {
        let mut perms = PERMS;
        perms.sort_by_key(|p| {
            let a = t.dims[usize::from(p[0])];
            let dim_b = t.dims[usize::from(p[1])];
            (a > dim_b, a, dim_b)
        });
        for perm in perms {
            if sb.expired() {
                break;
            }
            let [a, dim_b, c] = perm.map(|i| t.dims[usize::from(i)]);
            if !(MIN_P * MIN_N..=MAX_GL_A).contains(&a)
                || !(MIN_P * MIN_T..=MAX_DIM).contains(&dim_b)
                || !(MIN_N * MIN_T..=MAX_DIM).contains(&c)
            {
                continue;
            }
            let r = t.permute(perm.map(usize::from));
            if search_gl_subspaces(t, &r, perm, target_cap, floor_lower, depth, &mut best, &sb) {
                return best.map(|(lb, _, s)| (lb, s));
            }
        }
    }

    best.and_then(|(lb, _, step)| (lb > floor_lower).then_some((lb, step)))
}

/// Search for the strongest certified `CoupledConductors` lower bound strictly
/// above `floor_lower`. Strictly root-only (`!b.frontier`).
pub fn probe_lower(t: &TensorF2, floor_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    search_internal(t, None, floor_lower, MAX_CHILD_DEPTH, b)
}

impl Rule for CoupledConductors {
    fn id(&self) -> RuleId {
        RuleId::CoupledConductors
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
        match search_internal(s.tensor(), Some(s.cap()), 0, MAX_CHILD_DEPTH, &b) {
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
        let t = generate::mm(3, 4, 4).unwrap();
        let node = NodeState::new(t.clone(), 31);
        assert_eq!(
            CoupledConductors.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        assert_eq!(
            CoupledConductors.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Skip
        );
        assert!(probe_lower(&t, 0, &b).is_none());
    }
}
