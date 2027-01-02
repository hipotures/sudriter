//! Universal `SkewAugmentation` producer (SDT v2 opcode 40).
//!
//! Discovers finite-field skew-augmentation witnesses with `k = 2` or `k = 3`
//! displacement maps across all 6 axis permutations using slice kernel/image
//! coordinate grids (matching `skew.py`'s `find_skew`). Closes `MM 2x3x6 = 30`
//! exact, `MM 2x4x4 >= 25`, `MM 2x3x5 = 25`, `MM 2x3x4 = 20`, and general
//! binary tensors with compatible grid structure.
//!
//! Every emitted `Step::SkewAugmentation` is verified zero-trust via
//! `sudriter_cert::verify` before returning.
use super::*;
use std::collections::BTreeMap;
use sudriter_cert::{
    output_transfer::{FastField, PERMS, bbase_desc, btranspose},
    simultaneous_lifts::{first_irreducible_poly, slice_k},
    skew_augmentation::{
        MAX_B, MAX_C, Witness, apply_slice_ff, check_free_word_k, lower_bound_from_stats,
    },
};

const MAX_SEARCH_A: usize = 10;
const MAX_WALL: Duration = Duration::from_millis(500);
const MAX_FRONTIER_WALL: Duration = Duration::from_millis(2);

pub struct SkewAugmentation;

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

struct GridPattern {
    l: Vec<u32>,
    s: Vec<u32>,
    u: Vec<u32>,
    zs: Vec<Vec<u32>>,
}

fn grid_patterns(a: usize, g: &[Vec<usize>], ff: &FastField) -> Vec<GridPattern> {
    let n = g.len();
    let cols = g[0].len();
    let deg = ff.deg() as usize;
    let mut out = Vec::new();
    let mut power_lists: Vec<Vec<usize>> = Vec::new();
    let exps: Vec<usize> = (0..n).map(|j| (1usize << j) - 1).collect();
    if n >= 3 && 2 * exps[n - 1] < deg && exps[n - 1] < deg {
        power_lists.push(exps);
    }
    if n <= deg && n * cols <= deg {
        power_lists.push((0..n).collect());
    }
    for powers in power_lists {
        let ordinary = powers.iter().enumerate().all(|(i, &p)| i == p);
        let co = if ordinary {
            (0..cols).map(|j| 1u32 << (n * j)).collect::<Vec<_>>()
        } else {
            let mut rng = Rng(165);
            let mut found = None;
            for _ in 0..60 {
                let cand: Vec<u32> = (0..cols).map(|_| rng.nonzero_elem(ff.limit())).collect();
                let span_rk = rank(
                    cand.iter()
                        .flat_map(|&x| powers.iter().map(move |&p| ff.mul(1u32 << p, x))),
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
        let mut l = vec![0u32; a];
        let mut s = vec![0u32; a];
        let mut u = vec![0u32; a];
        let mut zs = Vec::with_capacity(n.saturating_sub(1));
        for (i, row) in g.iter().enumerate() {
            let mut z = vec![0u32; a];
            let pw = 1u32 << powers[i];
            for (j, &idx) in row.iter().enumerate() {
                l[idx] = ff.mul(pw, co[j]);
                z[idx] = co[j];
                if j == 1 {
                    s[idx] = pw;
                }
                if j == 2 {
                    u[idx] = pw;
                }
            }
            if i + 1 < n {
                zs.push(z);
            }
        }
        out.push(GridPattern { l, s, u, zs });
    }
    out
}

fn to_u16_vec(v: &[u32]) -> Vec<u16> {
    v.iter().map(|&x| x as u16).collect()
}

fn to_u16_mat(m: &[Vec<u32>]) -> Vec<Vec<u16>> {
    m.iter().map(|row| to_u16_vec(row)).collect()
}

fn bounded_budget(b: &Budget) -> Budget {
    if b.frontier {
        let mut sb = b.clone();
        sb.until = sb.until.min(Instant::now() + MAX_FRONTIER_WALL);
        return sb;
    }
    let remaining = b.until.saturating_duration_since(Instant::now());
    let slice = (remaining / 4).min(MAX_WALL);
    let mut sb = b.clone();
    sb.until = sb.until.min(Instant::now() + slice);
    sb
}

fn eligible_shape(dims: [usize; 3]) -> bool {
    PERMS.iter().any(|&p| {
        let [a, b, c] = p.map(|i| dims[usize::from(i)]);
        (3..=MAX_SEARCH_A).contains(&a) && (2..=MAX_B).contains(&b) && (3..=MAX_C).contains(&c)
    })
}

fn is_frontier_a(a: usize) -> bool {
    matches!(a, 6 | 8 | 9 | 10)
}

fn eligible_frontier_perm(dims: [usize; 3], perm: [u8; 3]) -> bool {
    let [a, b, c] = perm.map(|i| dims[usize::from(i)]);
    is_frontier_a(a) && (2..=MAX_B.min(14)).contains(&b) && (3..=MAX_C.min(32)).contains(&c)
}

fn eligible_frontier_shape(dims: [usize; 3]) -> bool {
    PERMS.iter().any(|&p| eligible_frontier_perm(dims, p))
}

fn search_internal(
    t: &TensorF2,
    target_cap: Option<usize>,
    floor_lower: usize,
    b: &Budget,
) -> Option<(usize, Step)> {
    let sb = bounded_budget(b);
    let mut best_lower = floor_lower;
    let mut best_step: Option<Step> = None;
    for perm in PERMS {
        if sb.expired() {
            break;
        }
        if b.frontier && !eligible_frontier_perm(t.dims, perm) {
            continue;
        }
        let r = t.permute(perm.map(usize::from));
        let [a, dim_b, c] = r.dims;
        if !(3..=MAX_SEARCH_A).contains(&a) || !(2..=MAX_B).contains(&dim_b) || !(3..=MAX_C).contains(&c)
        {
            continue;
        }
        let Some(g_grid) = grid(&r) else {
            continue;
        };
        let cols = g_grid[0].len();
        if cols < 3 {
            continue;
        }
        let Some(poly) = first_irreducible_poly(a as u8) else {
            continue;
        };
        let Ok(ff) = FastField::new(a as u8, poly) else {
            continue;
        };
        let d = r.support(2).len();
        for pat in grid_patterns(a, &g_grid, &ff) {
            if sb.expired() {
                break;
            }
            if rank(pat.l.iter().copied()) != a {
                continue;
            }
            for k in (2..=cols.saturating_sub(1).min(3)).rev() {
                if sb.expired() {
                    break;
                }
                if c < k + 1 || dim_b < k {
                    continue;
                }
                let mut masks = vec![pat.l.clone(), pat.s.clone(), pat.u.clone()];
                if k == 3 {
                    let mut extra = vec![0u32; a];
                    for row in &g_grid {
                        extra[row[3]] = pat.s[row[1]];
                    }
                    masks.push(extra);
                }
                let ms: Vec<Vec<Vec<u32>>> = masks.iter().map(|m| slice_k(&r, m)).collect();
                let mut eqs = Vec::with_capacity((k + 1) * c);
                for mat in &ms {
                    for o in 0..c {
                        eqs.push((0..dim_b).map(|j| mat[j][o]).collect::<Vec<u32>>());
                    }
                }
                let y_basis = ff.nullspace(&eqs, dim_b);
                let m_dim = y_basis.len();
                if m_dim < k {
                    continue;
                }
                for z_mask in &pat.zs {
                    if sb.expired() {
                        break;
                    }
                    let m_z = slice_k(&r, z_mask);
                    let mut v_rows = Vec::with_capacity(m_dim);
                    let mut xs = Vec::with_capacity(m_dim);
                    let mut ok = true;
                    for y in &y_basis {
                        let rhs = apply_slice_ff(&ff, &m_z, y);
                        let Some(x) = ff.solve(&ms[0], &rhs) else {
                            ok = false;
                            break;
                        };
                        v_rows.push(rhs);
                        xs.push(x);
                    }
                    if !ok {
                        continue;
                    }
                    let rk_v = ff.rank(&v_rows, c);
                    let mut all_rows = Vec::with_capacity((k + 1) * m_dim);
                    all_rows.extend(v_rows);
                    for n_mat in &ms[1..] {
                        for x in &xs {
                            all_rows.push(apply_slice_ff(&ff, n_mat, x));
                        }
                    }
                    let rk_all = ff.rank(&all_rows, c);
                    let g_val = rk_all.saturating_sub(rk_v);
                    let Ok(lb) = lower_bound_from_stats(d, m_dim, k, g_val) else {
                        continue;
                    };
                    if lb <= best_lower {
                        continue;
                    }
                    if target_cap.is_some_and(|cap| lb <= cap) {
                        continue;
                    }
                    if !check_free_word_k(&ff, &ms, dim_b, c) {
                        continue;
                    }
                    let w = Witness {
                        perm,
                        degree: a as u8,
                        poly,
                        k: k as u8,
                        masks: to_u16_mat(&masks),
                        z_mask: to_u16_vec(z_mask),
                        y: to_u16_mat(&y_basis),
                        x: to_u16_mat(&xs),
                    };
                    let step = Step::SkewAugmentation(Box::new(w));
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
    }
    best_step.map(|s| (best_lower, s))
}

/// Search for the strongest certified `SkewAugmentation` lower bound strictly
/// above `floor_lower`.
pub fn probe_lower(t: &TensorF2, floor_lower: usize, b: &Budget) -> Option<(usize, Step)> {
    if b.frontier || b.expired() || !eligible_shape(t.dims) {
        return None;
    }
    search_internal(t, None, floor_lower, b)
}

impl Rule for SkewAugmentation {
    fn id(&self) -> RuleId {
        RuleId::SkewAugmentation
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && s.cap < s.tensor.bits.len() && eligible_shape(s.tensor.dims))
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
    fn frontier_gate_allows_only_composite_axes_with_bounded_dims() {
        let mut b = Budget::new(500_000, Duration::from_secs(5));
        let t = generate::mm(2, 3, 6).unwrap();
        let node = NodeState::new(t.clone(), 29);
        assert_eq!(
            SkewAugmentation.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = true;
        // MM 2x3x6 has composite axis 6 with b=6<=14, c=12<=32 -> allowed on frontier.
        assert_eq!(
            SkewAugmentation.probe_with_budget(&node, EventMask::ROOT, &b),
            Applicability::Run
        );
        // probe_lower remains strictly root-only.
        assert!(probe_lower(&t, 0, &b).is_none());
        // Prime-only axes (no a in {6,8,9,10}) and oversized b/c skip in O(1).
        for dims in [[3, 5, 7], [4, 4, 4], [5, 7, 11], [6, 15, 33]] {
            let other = NodeState::new(TensorF2::zero(dims), 5);
            assert_eq!(
                SkewAugmentation.probe_with_budget(&other, EventMask::ROOT, &b),
                Applicability::Skip,
                "dims {dims:?} should skip SkewAugmentation on frontier"
            );
        }
    }
}
