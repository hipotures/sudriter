//! Universal `MovingProducts` producer (SDT v2 opcode 42).
//!
//! Discovers multivariate polynomial annihilating charts over
//! `F_2[t_1, ..., t_v]` with optional output transfers and recursive SDT v2
//! child proofs on binary-plane restrictions across all 6 axis permutations:
//! 1. Matching coordinate kernel/image slice grids (port of `discover.py`).
//! 2. Bounded `GL(a) x GL(b) x GL(c)`-invariant minimal-rank slice-class
//!    recovery (`a <= 16`) for arbitrarily basis-changed block tensors.
//! 3. Recursive child proof generation (`MovingProducts` first, then optional
//!    `MovingSkew`, `SkewAugmentation`, `SimultaneousLifts` fallback), sharing
//!    a single child proof via `ChildSpec::Shared` when all planes yield
//!    identical canonical restrictions, or deduplicating into
//!    `ChildSpec::Explicit` when planes differ (`<= MAX_CHILDREN`).
//!
//! Every emitted `Step::MovingProducts` is verified zero-trust via
//! `sudriter_cert::verify` before returning.
use super::*;
use std::collections::BTreeMap;
use sudriter_cert::{
    moving_products::{
        ChildSpec, MAX_CHILD_MONOS, MAX_CHILDREN, MAX_DIM, MAX_LIST, MAX_MONOS, MAX_VARS,
        MIN_LIST, PlaneBinding, Witness, canonical_restriction, decide, parse_chart,
        rref_subspaces,
    },
    output_transfer::{PERMS, bbase_desc, bnull_desc, btranspose},
};

const MAX_WALL: Duration = Duration::from_millis(500);
const MAX_GL_A: usize = 16;
const MAX_GL_SUB_DIM: usize = 7;
const MAX_GL_CLASSES: usize = 32;
const MAX_CHILD_DEPTH: usize = 2;

pub struct MovingProducts;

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
        (MIN_LIST..=MAX_DIM).contains(&a)
            && (MIN_LIST..=MAX_DIM).contains(&b)
            && (MIN_LIST..=MAX_DIM).contains(&c)
    })
}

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

fn build_chart(
    perm: [u8; 3],
    a_blocks: &[Vec<u32>],
    b_blocks: &[Vec<u32>],
    use_transfer: bool,
) -> Option<Witness> {
    let rows = a_blocks.len();
    if rows < 2 || b_blocks.len() != rows {
        return None;
    }
    let u = rows - 1;
    if !(1..=MAX_VARS).contains(&u) || u + 1 > MAX_MONOS {
        return None;
    }
    let n = a_blocks[0].len();
    let nb = b_blocks[0].len();
    if a_blocks.iter().any(|r| r.len() != n) || b_blocks.iter().any(|r| r.len() != nb) {
        return None;
    }
    let m = u.checked_mul(nb)?;
    if !(MIN_LIST..=MAX_LIST).contains(&n) || !(MIN_LIST..=MAX_LIST).contains(&m) {
        return None;
    }
    let num_monos = u + 1;
    let mut powers = Vec::with_capacity(num_monos);
    powers.push(vec![0u8; u]);
    for i in 0..u {
        let mut e = vec![0u8; u];
        e[i] = 1;
        powers.push(e);
    }
    let a_polys: Vec<Vec<u32>> = (0..n)
        .map(|col| (0..rows).map(|r| a_blocks[r][col]).collect())
        .collect();
    let mut b_polys = Vec::with_capacity(m);
    for (i, blk) in b_blocks[1..].iter().enumerate() {
        for (j, &x) in blk.iter().enumerate() {
            let mut poly = vec![0u32; num_monos];
            poly[0] = x;
            poly[i + 1] = b_blocks[0][j];
            b_polys.push(poly);
        }
    }
    let probes: Vec<u8> = (1..=u).map(|i| i as u8).collect();
    let transfers = if use_transfer {
        a_blocks[1..].to_vec()
    } else {
        Vec::new()
    };
    Some(Witness {
        perm,
        v: u as u8,
        powers,
        a_polys,
        b_polys,
        probes,
        transfers,
        child: None,
        children: Vec::new(),
    })
}

fn first_open_cap(stats: &sudriter_cert::moving_products::Stats) -> Option<usize> {
    let max_cap = stats
        .d
        .checked_add(stats.g_rank)?
        .checked_add(stats.n.checked_mul(stats.m)?)?
        .checked_add(stats.n.max(stats.m).checked_mul(2)?)?
        .checked_add(64)?;
    for cap in stats.d..=max_cap {
        if let Ok(false) = decide(stats, cap) {
            return Some(cap);
        }
    }
    None
}

fn solve_child_tensor(
    sample: &TensorF2,
    depth: usize,
    sb: &Budget,
) -> Option<(usize, Step)> {
    if sb.expired() {
        return None;
    }
    let mut best: Option<(usize, Step)> = None;
    if depth > 0 {
        if let Some((lb, step)) = search_internal(sample, None, 0, depth - 1, sb) {
            best = Some((lb, step));
        }
    }
    // Universal fallback to existing fast algebraic leaf rules if MovingProducts
    // did not find a child proof (or when depth == 0).
    let floor = best.as_ref().map_or(0, |(lb, _)| *lb);
    if !sb.expired() {
        let mut cb = sb.clone();
        cb.frontier = false;
        cb.stats = Arc::default();
        if let Some((lb, step)) = moving_skew::probe_lower(sample, floor, &cb)
            && lb > floor
            && sudriter_cert::verify(sample, lb - 1, &step).is_ok()
        {
            best = Some((lb, step));
        }
    }
    let floor = best.as_ref().map_or(0, |(lb, _)| *lb);
    if !sb.expired() {
        let mut cb = sb.clone();
        cb.frontier = false;
        cb.stats = Arc::default();
        if let Some((lb, step)) = skew_augmentation::probe_lower(sample, floor, &cb)
            && lb > floor
            && sudriter_cert::verify(sample, lb - 1, &step).is_ok()
        {
            best = Some((lb, step));
        }
    }
    let floor = best.as_ref().map_or(0, |(lb, _)| *lb);
    if !sb.expired() {
        let mut cb = sb.clone();
        cb.frontier = false;
        cb.stats = Arc::default();
        if let Some((lb, step)) = simultaneous_lifts::probe_lower(sample, floor, &cb)
            && lb > floor
            && sudriter_cert::verify(sample, lb - 1, &step).is_ok()
        {
            best = Some((lb, step));
        }
    }
    best
}

fn wire_len(step: &Step) -> usize {
    sudriter_cert::checkpoint_steps(step).map_or(usize::MAX, |b| b.len())
}

fn consider_step(
    t: &TensorF2,
    w: Witness,
    target_cap: Option<usize>,
    best: &mut Option<(usize, usize, Step)>,
) -> bool {
    let lb = if let Some(cap) = target_cap {
        let step = Step::MovingProducts(Box::new(w));
        if sudriter_cert::verify(t, cap, &step).is_ok() {
            let sz = wire_len(&step);
            let better = match best {
                None => true,
                Some((blb, bsz, _)) => cap + 1 > *blb || (cap + 1 == *blb && sz < *bsz),
            };
            if better {
                *best = Some((cap + 1, sz, step));
            }
            return true;
        }
        return false;
    } else {
        let Ok(data) = parse_chart(t, &w) else {
            return false;
        };
        let Some(lb) = first_open_cap(&data.stats) else {
            return false;
        };
        lb
    };
    if lb == 0 {
        return false;
    }
    let sz_better = match best {
        None => true,
        Some((blb, _, _)) => lb >= *blb,
    };
    if !sz_better {
        return false;
    }
    let step = Step::MovingProducts(Box::new(w));
    if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
        let sz = wire_len(&step);
        let better = match best {
            None => true,
            Some((blb, bsz, _)) => lb > *blb || (lb == *blb && sz < *bsz),
        };
        if better {
            *best = Some((lb, sz, step));
        }
    }
    false
}

fn evaluate_candidate(
    t: &TensorF2,
    w: Witness,
    target_cap: Option<usize>,
    depth: usize,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let Ok(data) = parse_chart(t, &w) else {
        return false;
    };
    let leaf_lb = first_open_cap(&data.stats).unwrap_or(0);
    if consider_step(t, w.clone(), target_cap, best) {
        return true;
    }
    if depth == 0
        || w.transfers.is_empty()
        || data.stats.n > 7
        || w.powers.len() > MAX_CHILD_MONOS
        || sb.expired()
    {
        return false;
    }

    let n = data.stats.n;
    let d = data.stats.d;
    let nu = data.stats.nu;
    let max_codim = if n <= 6 { 2usize.min(n - 1) } else { 1 };
    let floor_val = w.powers.len();

    for codim in 1..=max_codim {
        if sb.expired() {
            return false;
        }
        let Ok(planes) = rref_subspaces(n, n - codim) else {
            continue;
        };
        if planes.is_empty() {
            continue;
        }
        // Build canonical restrictions and deduplicate identical tensors.
        let mut unique: Vec<TensorF2> = Vec::new();
        let mut map_idx: Vec<usize> = Vec::with_capacity(planes.len());
        let mut ok = true;
        for ann in &planes {
            let Ok(sample) = canonical_restriction(&data.mats, ann) else {
                ok = false;
                break;
            };
            if let Some(pos) = unique.iter().position(|u| u == &sample) {
                map_idx.push(pos);
            } else {
                if unique.len() >= MAX_CHILDREN {
                    ok = false;
                    break;
                }
                map_idx.push(unique.len());
                unique.push(sample);
            }
        }
        if !ok || unique.is_empty() {
            continue;
        }

        // Solve each unique restricted tensor once.
        let mut child_lbs = Vec::with_capacity(unique.len());
        let mut child_steps = Vec::with_capacity(unique.len());
        for sample in &unique {
            let Some((l_g, cstep)) = solve_child_tensor(sample, depth, sb) else {
                ok = false;
                break;
            };
            if l_g == 0 || l_g > usize::from(u16::MAX) || l_g - 1 >= sample.bits.len() {
                ok = false;
                break;
            }
            child_lbs.push(l_g);
            child_steps.push(cstep);
        }
        if !ok {
            continue;
        }

        let (child_spec, children) = if unique.len() == 1 {
            (
                ChildSpec::Shared {
                    codim: codim as u8,
                    l_g: child_lbs[0] as u16,
                },
                vec![child_steps.remove(0)],
            )
        } else {
            let bindings = map_idx
                .iter()
                .map(|&idx| PlaneBinding {
                    l_g: child_lbs[idx] as u16,
                    child_idx: idx as u16,
                })
                .collect();
            (
                ChildSpec::Explicit {
                    codim: codim as u8,
                    num_children: unique.len() as u16,
                    bindings,
                },
                child_steps,
            )
        };

        // Compute effective stats for candidate bound scan.
        let mut w_child = w.clone();
        w_child.child = Some(child_spec);
        w_child.children = children;

        if let Some(cap) = target_cap {
            if consider_step(t, w_child, Some(cap), best) {
                return true;
            }
            continue;
        }

        // Fast local scan for first open cap using exact loss & point-count rules.
        let start = leaf_lb.max(d);
        let max_cap = d
            .saturating_add(data.stats.g_rank)
            .saturating_add(data.stats.n.saturating_mul(data.stats.m))
            .saturating_add(64);
        let mut found_lb = None;
        for cap in start..=max_cap {
            let mut st = data.stats.clone();
            let mut all_below = true;
            let mut points_sum = 0usize;
            for &idx in &map_idx {
                let l_g = child_lbs[idx];
                let s_g = d.saturating_sub(unique[idx].dims[2]);
                let base_g = l_g.saturating_add(s_g);
                if cap >= base_g.saturating_add(floor_val - 1) {
                    all_below = false;
                }
                if codim == 1 && st.iso {
                    points_sum = points_sum.saturating_add(cap.saturating_sub(base_g) / nu);
                }
            }
            st.loss = if all_below { codim } else { 0 };
            if codim == 1 && st.iso {
                st.points = Some(points_sum);
            }
            if let Ok(false) = decide(&st, cap) {
                found_lb = Some(cap);
                break;
            }
        }
        let Some(lb) = found_lb else {
            continue;
        };
        if lb <= leaf_lb {
            continue;
        }
        let better = match best {
            None => true,
            Some((blb, _, _)) => lb >= *blb,
        };
        if !better {
            continue;
        }
        let step = Step::MovingProducts(Box::new(w_child));
        if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
            let sz = wire_len(&step);
            let strictly_better = match best {
                None => true,
                Some((blb, bsz, _)) => lb > *blb || (lb == *blb && sz < *bsz),
            };
            if strictly_better {
                *best = Some((lb, sz, step));
            }
        }
    }
    false
}

fn search_grid(
    t: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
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
    let rows = a_grid.len();
    if rows < 2 || rows > MAX_VARS + 1 || b_grid.len() != rows {
        return false;
    }
    if a_grid[0].len() < MIN_LIST || b_grid[0].len() < MIN_LIST {
        return false;
    }
    let mut b_ordered: Vec<Vec<usize>> = Vec::with_capacity(rows);
    let mut used = vec![false; rows];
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

    for use_transfer in [true, false] {
        if sb.expired() {
            return false;
        }
        let Some(w) = build_chart(perm, &a_blocks, &b_blocks, use_transfer) else {
            continue;
        };
        if parse_chart(t, &w).is_err() {
            continue;
        }
        if evaluate_candidate(t, w, target_cap, depth, best, sb) {
            return true;
        }
        // First valid proposal (preferring transfer=true) matches discover.py.
        break;
    }
    false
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

/// Bounded `GL(a) x GL(b) x GL(c)`-invariant recovery of matched block charts
/// from minimal-rank slice classes (handles arbitrary dense invertible basis
/// changes on `MM 2x3x7..9`, `MM 2x4x4..5`, `MM 3x3x4`, `MM 3x4x4`, `MM 4x4x4`).
fn search_gl_subspaces(
    t: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    target_cap: Option<usize>,
    depth: usize,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let [a, b, c] = r.dims;
    if a > MAX_GL_A || a < 4 || b < 4 {
        return false;
    }
    let mut sl = vec![0u32; b];
    let mut prev = 0u32;
    let mut min_rk = b - 1;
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
    if min_rk == 0 || min_rk >= b || by_key.len() < 2 {
        return false;
    }

    let mut classes = Vec::with_capacity(by_key.len());
    for (row_key, vecs) in by_key {
        let u_basis = bbase_desc(&vecs);
        if (MIN_LIST..=MAX_GL_SUB_DIM).contains(&u_basis.len()) {
            classes.push(GlClass { u_basis, row_key });
        }
    }
    if classes.len() < 2 {
        return false;
    }

    // Attempt 1: full P-block direct-sum decomposition (handles MM n x P x M with
    // arbitrary GL(a) x GL(b) x GL(c) basis changes, exploiting GL(P) invariance!).
    let m_blk = min_rk;
    if m_blk >= MIN_LIST && b % m_blk == 0 {
        let p_blocks = b / m_blk;
        if (2..=MAX_VARS + 1).contains(&p_blocks) && a % p_blocks == 0 {
            let n_blk = a / p_blocks;
            let same_dim: Vec<&GlClass> = classes
                .iter()
                .filter(|cl| cl.u_basis.len() == n_blk)
                .collect();
            if same_dim.len() >= p_blocks && (MIN_LIST..=MAX_GL_SUB_DIM).contains(&n_blk) {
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
                if picked.len() == p_blocks
                    && cur_rk == a
                    && align_and_try(t, r, perm, &picked, n_blk, m_blk, target_cap, depth, best, sb)
                {
                    return true;
                }
            }
        }
    }

    // Attempt 2: pair of matched classes (P = 2, u = 1) even with extra arbitrary slices.
    let mut tmp = vec![0u32; b];
    for i0 in 0..classes.len() {
        if sb.expired() {
            return false;
        }
        let c0 = &classes[i0];
        let n = c0.u_basis.len();
        let k0 = bnull_desc(&c0.row_key, b);
        let m = k0.len();
        if !(MIN_LIST..=MAX_LIST).contains(&m) {
            continue;
        }
        for c1 in &classes[(i0 + 1)..] {
            if sb.expired() {
                return false;
            }
            if c1.u_basis.len() != n {
                continue;
            }
            let k1 = bnull_desc(&c1.row_key, b);
            if k1.len() != m {
                continue;
            }
            if rank(c0.u_basis.iter().chain(&c1.u_basis).copied()) < 2 * n
                || rank(k0.iter().chain(&k1).copied()) < 2 * m
            {
                continue;
            }
            let mut u1_by_im: BTreeMap<Vec<u32>, u32> = BTreeMap::new();
            for x1 in span_nonzero(&c1.u_basis) {
                eval_slice(r, x1, &mut tmp);
                u1_by_im.entry(bbase_desc(&tmp)).or_insert(x1);
            }
            let mut piv_a0 = [0u32; 32];
            let mut a0 = Vec::with_capacity(n);
            let mut a1 = Vec::with_capacity(n);
            for x0 in span_nonzero(&c0.u_basis) {
                eval_slice(r, x0, &mut tmp);
                if let Some(&x1) = u1_by_im.get(&bbase_desc(&tmp))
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
            let mut sl0 = vec![0u32; b];
            let mut sl1 = vec![0u32; b];
            let mut aligned = None;
            for idx in 0..n {
                eval_slice(r, a0[idx], &mut sl0);
                eval_slice(r, a1[idx], &mut sl1);
                let src: Vec<u32> = k0.iter().map(|&k| apply_slice(&sl1, k)).collect();
                if rank(src.iter().copied()) != m {
                    continue;
                }
                let mut b0 = Vec::with_capacity(m);
                let mut ok = true;
                for &v1 in &k1 {
                    let Some(mask) = solve_f2_mask(&src, apply_slice(&sl0, v1)) else {
                        ok = false;
                        break;
                    };
                    let mut v0 = 0u32;
                    for ki in ones(mask) {
                        v0 ^= k0[ki];
                    }
                    b0.push(v0);
                }
                if ok && rank(b0.iter().copied()) == m {
                    aligned = Some((b0, k1.clone()));
                    break;
                }
            }
            let Some((b0, b1)) = aligned else {
                continue;
            };
            let a_blocks = vec![a0, a1];
            let b_blocks = vec![b1, b0];
            for use_transfer in [true, false] {
                if let Some(w) = build_chart(perm, &a_blocks, &b_blocks, use_transfer)
                    && parse_chart(t, &w).is_ok()
                {
                    if evaluate_candidate(t, w, target_cap, depth, best, sb) {
                        return true;
                    }
                    break;
                }
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn align_and_try(
    t: &TensorF2,
    r: &TensorF2,
    perm: [u8; 3],
    picked: &[&GlClass],
    n_blk: usize,
    m_blk: usize,
    target_cap: Option<usize>,
    depth: usize,
    best: &mut Option<(usize, usize, Step)>,
    sb: &Budget,
) -> bool {
    let [_, b, _] = r.dims;
    let p_blocks = picked.len();
    let mut k_blocks: Vec<Vec<u32>> = Vec::with_capacity(p_blocks);
    for idx in 0..p_blocks {
        let mut constraints: Vec<u32> = Vec::new();
        for (other, cl) in picked.iter().enumerate() {
            if other != idx {
                constraints.extend_from_slice(&cl.row_key);
            }
        }
        let basis = bnull_desc(&constraints, b);
        if basis.len() != m_blk {
            return false;
        }
        k_blocks.push(basis);
    }
    if rank(k_blocks.iter().flat_map(|kb| kb.iter().copied())) != b {
        return false;
    }

    // Align every a_r (r >= 1) to a_0 by matching slice images in C.
    let mut tmp = vec![0u32; b];
    let mut maps_by_im: Vec<BTreeMap<Vec<u32>, u32>> = Vec::with_capacity(p_blocks);
    for cl in picked {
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
    if a_blocks.iter().any(|ab| ab.len() != n_blk || rank(ab.iter().copied()) != n_blk) {
        return false;
    }

    // Align every b_r (r >= 1) to b_0 = k_blocks[0] so T(a_0[i], b_0[j]) == T(a_r[i], b_r[j]).
    let b0 = k_blocks[0].clone();
    let mut b_blocks: Vec<Vec<u32>> = Vec::with_capacity(p_blocks);
    b_blocks.push(b0.clone());
    let mut sl0 = vec![0u32; b];
    let mut slr = vec![0u32; b];
    eval_slice(r, a_blocks[0][0], &mut sl0);
    let mut src = Vec::with_capacity(m_blk);
    for r_idx in 1..p_blocks {
        eval_slice(r, a_blocks[r_idx][0], &mut slr);
        src.clear();
        for &k in &k_blocks[r_idx] {
            src.push(apply_slice(&slr, k));
        }
        if rank(src.iter().copied()) != m_blk {
            return false;
        }
        let mut br = Vec::with_capacity(m_blk);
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
        if rank(br.iter().copied()) != m_blk {
            return false;
        }
        b_blocks.push(br);
    }

    for use_transfer in [true, false] {
        if let Some(w) = build_chart(perm, &a_blocks, &b_blocks, use_transfer)
            && parse_chart(t, &w).is_ok()
        {
            if evaluate_candidate(t, w, target_cap, depth, best, sb) {
                return true;
            }
            break;
        }
    }
    false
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
        if !(MIN_LIST..=MAX_DIM).contains(&a)
            || !(MIN_LIST..=MAX_DIM).contains(&dim_b)
            || !(MIN_LIST..=MAX_DIM).contains(&c)
        {
            continue;
        }
        let r = t.permute(perm.map(usize::from));
        if search_grid(t, &r, perm, target_cap, depth, &mut best, &sb) {
            return best.map(|(lb, _, s)| (lb, s));
        }
    }

    // Pass 2: if no coordinate grid closed the target (or no chart was found),
    // run bounded GL-invariant minimal-rank class recovery, preferring smaller `a`.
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
            if !(MIN_LIST..=MAX_GL_A).contains(&a)
                || !(MIN_LIST..=MAX_DIM).contains(&dim_b)
                || !(MIN_LIST..=MAX_DIM).contains(&c)
            {
                continue;
            }
            let r = t.permute(perm.map(usize::from));
            if search_gl_subspaces(t, &r, perm, target_cap, depth, &mut best, &sb) {
                return best.map(|(lb, _, s)| (lb, s));
            }
        }
    }

    best.and_then(|(lb, _, step)| (lb > floor_lower).then_some((lb, step)))
}

/// Search for the strongest certified `MovingProducts` lower bound strictly
/// above `floor_lower`. Strictly root-only (`!b.frontier`).
pub fn probe_lower(t: &TensorF2, floor_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    search_internal(t, None, floor_lower, MAX_CHILD_DEPTH, b)
}

impl Rule for MovingProducts {
    fn id(&self) -> RuleId {
        RuleId::MovingProducts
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
        let t = generate::mm(4, 4, 4).unwrap();
        let node = NodeState::new(t.clone(), 35);
        assert_eq!(
            MovingProducts.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        assert_eq!(
            MovingProducts.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Skip
        );
        assert!(probe_lower(&t, 0, &b).is_none());
    }
}
