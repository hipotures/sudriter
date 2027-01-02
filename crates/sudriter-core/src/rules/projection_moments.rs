//! Universal root-only `ProjectionMoments` producer (SDT v2 opcode 45).
//!
//! Strictly root-only (`!b.frontier`), tightly budgeted (`<= 250ms`), and
//! completely tensor-name / shape / MM agnostic across all 6 `S_3` axis
//! permutations and `GL(a) x GL(b) x GL(c)` basis changes:
//! 1. Discovers candidate `(x, y, z)` block-diagonal / quotient-diagonal charts
//!    from coordinate kernel/image slice grids (`a, b, c <= 32`) or bounded
//!    `GL`-invariant minimal-rank slice-class recovery (`a <= 16`).
//! 2. Evaluates the exact pure-leaf `projection_moments::Checker` (no child
//!    proofs emitted on the wire).
//! 3. Self-verifies every emitted `Step::ProjectionMoments` via
//!    `sudriter_cert::verify` before returning.
use super::*;
use std::collections::BTreeMap;
use sudriter_cert::{
    output_transfer::{PERMS, bbase_desc, bnull_desc, btranspose},
    projection_moments::{
        Checker, MAX_CAP, MAX_DIM, MAX_GRID, MIN_GRID, Witness, inspect, order,
    },
};

const MAX_WALL: Duration = Duration::from_millis(250);
const MAX_GL_A: usize = 16;
const MAX_GL_SUB_DIM: usize = MAX_GRID;
const MAX_GL_CLASSES: usize = 32;

pub struct ProjectionMoments;

fn bounded_budget(b: &Budget) -> Budget {
    let remaining = b.until.saturating_duration_since(Instant::now());
    let slice = (remaining / 4).min(MAX_WALL);
    let mut sb = b.clone();
    sb.until = sb.until.min(Instant::now() + slice);
    sb
}

fn eligible_shape(dims: [usize; 3]) -> bool {
    let min_side = MIN_GRID * MIN_GRID;
    dims.iter().all(|&d| (min_side..=MAX_DIM).contains(&d))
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

fn wire_len(step: &Step) -> usize {
    sudriter_cert::checkpoint_steps(step).map_or(usize::MAX, |b| b.len())
}

#[allow(clippy::too_many_arguments)]
fn evaluate_chart(
    t_tensor: &TensorF2,
    perm: [u8; 3],
    a_blocks: &[Vec<u32>],
    b_blocks: &[Vec<u32>],
    target_cap: Option<usize>,
    floor_lower: usize,
    checker: &mut Checker,
    best: &mut Option<(usize, usize, Step)>,
) -> bool {
    let y = a_blocks.len();
    if !(MIN_GRID..=MAX_GRID).contains(&y) || b_blocks.len() != y {
        return false;
    }
    let x = a_blocks[0].len();
    let z = b_blocks[0].len();
    if !(MIN_GRID..=MAX_GRID).contains(&x) || !(MIN_GRID..=MAX_GRID).contains(&z) {
        return false;
    }
    if a_blocks.iter().any(|r| r.len() != x) || b_blocks.iter().any(|r| r.len() != z) {
        return false;
    }
    let a_masks: Vec<u32> = a_blocks.iter().flat_map(|r| r.iter().copied()).collect();
    let b_masks: Vec<u32> = b_blocks.iter().flat_map(|r| r.iter().copied()).collect();
    let Ok(info) = inspect(t_tensor, perm, x, y, z, &a_masks, &b_masks) else {
        return false;
    };

    let make_step = || {
        Step::ProjectionMoments(Box::new(Witness {
            perm,
            x: x as u8,
            y: y as u8,
            z: z as u8,
            a_masks: a_masks.clone(),
            b_masks: b_masks.clone(),
        }))
    };

    let ds = order(info.x, info.y, info.z);
    let consider = |lb: usize, best: &mut Option<(usize, usize, Step)>| -> bool {
        if lb == 0 || lb <= floor_lower || lb - 1 > MAX_CAP || lb - 1 >= t_tensor.bits.len() {
            return false;
        }
        let step = make_step();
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
        let Some(r_adj) = i128::from(cap as u64).checked_sub(info.bonus) else {
            return false;
        };
        if cap <= MAX_CAP
            && checker.decide(ds, r_adj).is_ok_and(|d| d.is_unsat())
            && consider(cap + 1, best)
        {
            return true;
        }
        return false;
    }

    // Probing mode: find the smallest open r_adj strictly above floor_lower - bonus.
    let start_adj = (i128::from(floor_lower as u64) - info.bonus)
        .max(checker.grid(ds) - 1);
    let max_adj = (info.x * info.y * info.z) as i128;
    if start_adj >= max_adj {
        return false;
    }
    if !checker.decide(ds, start_adj).is_ok_and(|d| d.is_unsat()) {
        return false;
    }
    let mut open_adj = start_adj + 1;
    while open_adj < max_adj && checker.decide(ds, open_adj).is_ok_and(|d| d.is_unsat()) {
        open_adj += 1;
    }
    let lb_i128 = open_adj + info.bonus;
    if lb_i128 > 0
        && let Ok(lb) = usize::try_from(lb_i128)
    {
        consider(lb, best);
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
    checker: &mut Checker,
    best: &mut Option<(usize, usize, Step)>,
) -> bool {
    let [_, b, _] = r.dims;
    let Some(a_grid) = grid(r) else {
        return false;
    };
    let Some(b_grid) = grid(&r.permute([1, 0, 2])) else {
        return false;
    };
    let y = a_grid.len();
    if !(MIN_GRID..=MAX_GRID).contains(&y) || b_grid.len() != y {
        return false;
    }
    let x = a_grid[0].len();
    let z = b_grid[0].len();
    if !(MIN_GRID..=MAX_GRID).contains(&x) || !(MIN_GRID..=MAX_GRID).contains(&z) {
        return false;
    }

    let mut b_ordered: Vec<Vec<usize>> = Vec::with_capacity(y);
    let mut used = vec![false; y];
    for left in &a_grid {
        let mut matched = None;
        for (j, right) in b_grid.iter().enumerate() {
            let nonzero = left
                .iter()
                .any(|&u| right.iter().any(|&v| r.bits[u * b + v] != 0));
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
        .map(|row| row.iter().map(|&u| 1u32 << u).collect())
        .collect();
    let b_blocks: Vec<Vec<u32>> = b_ordered
        .iter()
        .map(|row| row.iter().map(|&v| 1u32 << v).collect())
        .collect();

    evaluate_chart(
        t_tensor,
        perm,
        &a_blocks,
        &b_blocks,
        target_cap,
        floor_lower,
        checker,
        best,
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

/// Bounded `GL(a) x GL(b) x GL(c)`-invariant recovery of matched `(x, y, z)`
/// block charts from minimal-rank slice classes (covers dense GL-scrambled
/// `MM 3x4x4`, `3x4x5`, `3x5x5`, `4x4x4`, `4x4x5`, `4x4x6`, etc.).
#[allow(clippy::too_many_arguments)]
fn search_gl_subspaces(
    t_tensor: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
    floor_lower: usize,
    checker: &mut Checker,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let [a, b, c] = r.dims;
    let min_side = MIN_GRID * MIN_GRID;
    if !(min_side..=MAX_GL_A).contains(&a) || b < min_side || c < min_side {
        return false;
    }
    let mut sl = vec![0u32; b];
    let mut prev = 0u32;
    let mut min_rk = (b - 1).min(MAX_GRID);
    let mut by_key: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
    let total = 1u32 << a;
    for step in 1..total {
        if step & 1023 == 0 && sb.expired() {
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
    if min_rk < MIN_GRID || min_rk >= b || by_key.len() < MIN_GRID {
        return false;
    }

    let mut classes = Vec::with_capacity(by_key.len());
    for (row_key, vecs) in by_key {
        let u_basis = bbase_desc(&vecs);
        if (MIN_GRID..=MAX_GL_SUB_DIM).contains(&u_basis.len()) {
            classes.push(GlClass { u_basis, row_key });
        }
    }
    if classes.len() < MIN_GRID {
        return false;
    }

    let z_blk = min_rk;
    if !(MIN_GRID..=MAX_GRID).contains(&z_blk) || b % z_blk != 0 {
        return false;
    }
    let y_blk = b / z_blk;
    if !(MIN_GRID..=MAX_GRID).contains(&y_blk) || a % y_blk != 0 {
        return false;
    }
    let x_blk = a / y_blk;
    if !(MIN_GRID..=MAX_GRID).contains(&x_blk) || x_blk * z_blk > c {
        return false;
    }
    let same_dim: Vec<&GlClass> = classes
        .iter()
        .filter(|cl| cl.u_basis.len() == x_blk)
        .collect();
    if same_dim.len() < y_blk {
        return false;
    }
    let mut picked: Vec<&GlClass> = Vec::with_capacity(y_blk);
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
        if next_rk == cur_rk + x_blk {
            piv = tmp_piv;
            cur_rk = next_rk;
            picked.push(cl);
            if picked.len() == y_blk {
                break;
            }
        }
    }
    if picked.len() != y_blk || cur_rk != a {
        return false;
    }

    let mut k_blocks: Vec<Vec<u32>> = Vec::with_capacity(y_blk);
    for idx in 0..y_blk {
        let mut constraints: Vec<u32> = Vec::new();
        for (other, cl) in picked.iter().enumerate() {
            if other != idx {
                constraints.extend_from_slice(&cl.row_key);
            }
        }
        let basis = bnull_desc(&constraints, b);
        if basis.len() != z_blk {
            return false;
        }
        k_blocks.push(basis);
    }
    if rank(k_blocks.iter().flat_map(|kb| kb.iter().copied())) != b {
        return false;
    }

    let mut tmp = vec![0u32; b];
    let mut maps_by_im: Vec<BTreeMap<Vec<u32>, u32>> = Vec::with_capacity(y_blk);
    for cl in &picked {
        let mut m: BTreeMap<Vec<u32>, u32> = BTreeMap::new();
        for x in span_nonzero(&cl.u_basis) {
            eval_slice(r, x, &mut tmp);
            m.entry(bbase_desc(&tmp)).or_insert(x);
        }
        maps_by_im.push(m);
    }
    let mut a_blocks: Vec<Vec<u32>> = (0..y_blk).map(|_| Vec::with_capacity(x_blk)).collect();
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
            if a_blocks[0].len() == x_blk {
                break;
            }
        }
    }
    if a_blocks
        .iter()
        .any(|ab| ab.len() != x_blk || rank(ab.iter().copied()) != x_blk)
    {
        return false;
    }

    let b0 = k_blocks[0].clone();
    let mut b_blocks: Vec<Vec<u32>> = Vec::with_capacity(y_blk);
    b_blocks.push(b0.clone());
    let mut sl0 = vec![0u32; b];
    let mut slr = vec![0u32; b];
    eval_slice(r, a_blocks[0][0], &mut sl0);
    let mut src = Vec::with_capacity(z_blk);
    for r_idx in 1..y_blk {
        eval_slice(r, a_blocks[r_idx][0], &mut slr);
        src.clear();
        for &k in &k_blocks[r_idx] {
            src.push(apply_slice(&slr, k));
        }
        if rank(src.iter().copied()) != z_blk {
            return false;
        }
        let mut br = Vec::with_capacity(z_blk);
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
        if rank(br.iter().copied()) != z_blk {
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
        checker,
        best,
    )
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
    let mut checker = Checker::new();
    let mut best: Option<(usize, usize, Step)> = None;

    // Pass 1: fast coordinate kernel/image grid discovery across all 6 orientations.
    // Prefer the orientation giving the smallest certificate payload.
    let mut grid_perms = PERMS;
    grid_perms.sort_by_key(|p| {
        let a = t.dims[usize::from(p[0])];
        let b = t.dims[usize::from(p[1])];
        (a + b, a, b)
    });
    for perm in grid_perms {
        if sb.expired() {
            break;
        }
        let r = t.permute(perm.map(usize::from));
        search_grid(t, &r, perm, target_cap, floor_lower, &mut checker, &mut best);
    }
    if target_cap.is_some() && best.is_some() {
        return best.map(|(lb, _, s)| (lb, s));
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
            let a = t.dims[usize::from(perm[0])];
            if a > MAX_GL_A {
                continue;
            }
            let r = t.permute(perm.map(usize::from));
            if search_gl_subspaces(
                t,
                &r,
                perm,
                target_cap,
                floor_lower,
                &mut checker,
                &mut best,
                &sb,
            ) {
                return best.map(|(lb, _, s)| (lb, s));
            }
        }
    }

    best.and_then(|(lb, _, step)| (lb > floor_lower).then_some((lb, step)))
}

/// Search for the strongest certified `ProjectionMoments` lower bound strictly
/// above `floor_lower`. Strictly root-only (`!b.frontier`).
pub fn probe_lower(t: &TensorF2, floor_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    search_internal(t, None, floor_lower, b)
}

impl Rule for ProjectionMoments {
    fn id(&self) -> RuleId {
        RuleId::ProjectionMoments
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
        let t = generate::mm(4, 4, 4).unwrap();
        let node = NodeState::new(t.clone(), 38);
        assert_eq!(
            ProjectionMoments.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        assert_eq!(
            ProjectionMoments.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Skip
        );
        assert!(probe_lower(&t, 0, &b).is_none());
    }
}
