use super::*;
use rayon::prelude::*;
pub struct MixedGrid;
impl MixedGrid {
    pub fn eligible(dims: [usize; 3], cap: Option<usize>) -> bool {
        Self::shape_filter(dims, cap.unwrap_or(2)).is_none()
    }

    pub fn shape_filter([a, b, c]: [usize; 3], cap: usize) -> Option<&'static str> {
        if !(2..=9).contains(&a) || !(2..=9).contains(&b) {
            return Some("Grid verification needs both input dimensions in 2…9");
        }
        if a + b > 16 && !(2..=c + 1).contains(&cap) {
            return Some("Large grids use output flattenings and need target in 2…c+1");
        }
        if !(2..=c + 7).contains(&cap) {
            return Some("Needs target in 2…c+7");
        }
        None
    }

    // Called only after the eligibility probe. Each cell spends two terms
    // and removes one coordinate from each of the two short axes.
    fn within_slice(s: &NodeState, nodes: usize) -> bool {
        let [a, b, _] = s.tensor.dims;
        let cap = s.cap - 2;
        if cap >= (a - 1) * (b - 1) {
            // Every cell has a coordinate decomposition within the cap.
            // An empty set of cell exclusions cannot feed Cross or Tight.
            return false;
        }
        let (m, n) = (1usize << (a - 1), 1usize << (b - 1));
        let cells = m * n;
        if cells > nodes {
            return false;
        }
        let output = s.ranks()[2];
        if cap < output {
            // A large grid uses one mask pair and one rank test per cell.
            // Smaller grids can continue with the local leaf allowance.
            return true;
        }
        if a + b > 16 {
            return false;
        }
        let deficit = cap - output;
        if deficit > 5 {
            // Projection can only increase the label deficit. The finite
            // leaf partition supports at most five additional generators.
            return false;
        }
        // Estimate one pass from the nonzero factor pairs in a class table
        // and the labels at the minimum projected deficit. A skipped grid
        // contributes no evidence to the proof.
        let products = (m - 1) * (n - 1);
        cells * (products + (1usize << deficit)) <= nodes
    }

    // A direction already at or below the cell cap after one quotient
    // leaves its entire row or column open to the output flattening test.
    // Pick a hyperplane avoiding these directions whenever possible.
    fn flat_plan(t: &TensorF2, cap: usize, b: &Budget) -> Option<[u32; 2]> {
        let mut masks = [0; 2];
        for (axis, mask) in masks.iter_mut().enumerate() {
            let mut basis = [0; 32];
            let end = 1u32 << t.dims[axis];
            for x in 1..end {
                if b.expired() {
                    return None;
                }
                if rank(t.quotient(axis, x).bits) <= cap {
                    sudriter_cert::insert(&mut basis, x);
                }
            }
            *mask = (1..end)
                .filter(|&h| basis[..t.dims[axis]].iter().all(|&x| parity(h, x) == 0))
                .max_by_key(|&h| rank(t.contraction(axis, h)))?;
        }
        Some(masks)
    }

    // Evaluate the remaining quotient directly. Its pivot column becomes
    // zero, so retaining it leaves the output flattening rank unchanged.
    fn flat_excludes(row: &TensorF2, y: u32, cap: usize) -> bool {
        let pivot = y.trailing_zeros() as usize;
        let mut basis = [0; 32];
        let mut size = 0;
        for v in row.bits.chunks_exact(row.dims[1]) {
            for (j, &x) in v.iter().enumerate() {
                let z = if y & (1 << j) == 0 { x } else { x ^ v[pivot] };
                if sudriter_cert::insert(&mut basis, z) {
                    size += 1;
                    if size > cap {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn full_plans(t: &TensorF2, optimized: bool) -> [[u32; 2]; 3] {
        let high = |a: usize| {
            (1..1 << t.dims[a])
                .max_by_key(|&h| rank(t.contraction(a, h)))
                .unwrap()
        };
        let default = [1 << (t.dims[0] - 1), 1 << (t.dims[1] - 1)];
        let strong = [high(0), high(1)];
        // Low-rank masks limit exceptional directions. Require a nonzero
        // double contraction so that a tight basis must cross the other mask.
        let low = |a: usize| {
            let n = t.dims[a];
            let mut v = (1..1 << n)
                .map(|h| (rank(t.contraction(a, h)), h))
                .filter(|x| x.0 != 0)
                .collect::<Vec<_>>();
            v.sort_by_key(|&(k, h)| (k, std::cmp::Reverse(h)));
            v
        };
        let ha = low(0);
        let hb = low(1);
        let first = ha
            .first()
            .and_then(|&(_, h)| {
                let rows = t.contraction(0, h);
                hb.iter()
                    .find(|&&(_, k)| ones(k).fold(0, |m, i| m ^ rows[i]) != 0)
                    .map(|&(_, k)| [h, k])
            })
            .unwrap_or(default);
        if optimized {
            [first, default, strong]
        } else {
            [default, default, strong]
        }
    }
}
impl Rule for MixedGrid {
    fn id(&self) -> RuleId {
        RuleId::MixedGrid
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && Self::eligible(s.tensor.dims, Some(s.cap)))
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        app(self.probe(s, e) == Applicability::Run && Self::within_slice(s, b.nodes))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let t = &s.tensor;
        let flat_only = t.dims[0] + t.dims[1] > 16;
        let plans = if flat_only {
            let Some(masks) = Self::flat_plan(t, s.cap - 2, &b) else {
                return Open;
            };
            [masks; 3]
        } else {
            Self::full_plans(t, b.optimized)
        };
        for (index, masks) in plans.into_iter().enumerate() {
            if plans[..index].contains(&masks) {
                continue;
            }
            let vs: [Vec<_>; 2] = std::array::from_fn(|a| directions(s.tensor.dims[a], masks[a]));
            let [m, n] = vs.each_ref().map(Vec::len);
            let mut grid = Grid {
                masks,
                cells: vec![None; m * n],
                removals: vec![],
                conflict: 0,
            };
            // Share the node budget across all cells for both root and frontier
            // passes so one grid cannot multiply b.nodes by m * n.
            let per_cell = (b.nodes / (m * n)).max(usize::from(!flat_only));
            for limit in [4096.min(per_cell), per_cell] {
                if b.expired() {
                    return Open;
                }

                let stats = &b.stats;
                stats.planned.store((m * n) as u64, Relaxed);
                stats.cells.store(0, Relaxed);
                stats.excluded.store(0, Relaxed);
                for v in &stats.cell_rules {
                    v.store(0, Relaxed)
                }
                let t = &s.tensor;
                let cap = s.cap - 2;
                let rows: Vec<_> = vs[0].iter().map(|&x| t.quotient(0, x)).collect();
                // Fast initial-row sample check for large high-gap grids: if an
                // entire sample row closes zero cells, bail out without scanning
                // all m * n cells. Cells evaluated here are reused below.
                let sampled = if !flat_only && m * n >= 2048 && cap > t.dims[2] {
                    let count = n.min(32);
                    let mut hits = 0usize;
                    for (i, cell) in grid.cells[..count].iter_mut().enumerate() {
                        if b.expired() {
                            return Open;
                        }
                        if cell.is_none() {
                            let mut child = NodeState::new(rows[0].quotient(1, vs[1][i]), cap);
                            if let Excluded(step) = leaf(&mut child, &b.limited(limit)) {
                                *cell = Some(step);
                            }
                        }
                        if let Some(p) = cell {
                            hits += 1;
                            stats.excluded.fetch_add(1, Relaxed);
                            let k = NAMES
                                .iter()
                                .position(|&x| x == p.name())
                                .unwrap_or(RuleId::Concision as usize);
                            stats.cell_rules[k].fetch_add(1, Relaxed);
                        }
                        stats.cells.fetch_add(1, Relaxed);
                    }
                    if hits == 0 {
                        return Open;
                    }
                    count
                } else {
                    0
                };
                grid.cells[sampled..]
                    .par_iter_mut()
                    .enumerate()
                    .with_min_len(if b.branch_stop.is_some() { m * n } else { 4 })
                    .for_each(|(offset, cell)| {
                        let i = sampled + offset;
                        if b.expired() {
                            return;
                        }
                        if flat_only {
                            if Self::flat_excludes(&rows[i / n], vs[1][i % n], cap) {
                                *cell = Some(Step::Flat(2));
                            }
                        } else if cell.is_none() {
                            let mut child =
                                NodeState::new(rows[i / n].quotient(1, vs[1][i % n]), cap);
                            if let Excluded(step) = leaf(&mut child, &b.limited(limit)) {
                                *cell = Some(step)
                            }
                        }
                        if let Some(p) = cell {
                            stats.excluded.fetch_add(1, Relaxed);
                            let k = NAMES
                                .iter()
                                .position(|&x| x == p.name())
                                .unwrap_or(RuleId::Concision as usize);
                            stats.cell_rules[k].fetch_add(1, Relaxed);
                        }
                        stats.cells.fetch_add(1, Relaxed);
                    });
                if b.expired() {
                    return Open;
                }
                s.grid = Some(grid);
                if let Excluded(proof) = dispatch(&profile::Profile, s, EventMask::GRID, &b) {
                    return Excluded(proof);
                }
                grid = s.grid.take().unwrap();
                grid.removals.clear();
                // If zero cells close above the output rank, escalating limit
                // or trying alternate plans only burns budget. Scheduling only.
                if cap > s.tensor.dims[2] && grid.cells.iter().all(Option::is_none) {
                    return Open;
                }
                if flat_only || limit >= per_cell {
                    break;
                }
            }
        }
        Open
    }
}
/// Solver-side view of a partial product cover. Missing cells are always live.
pub(super) struct Graph {
    pub dirs: [Vec<u32>; 2],
    pub live: [Vec<bool>; 2],
    pub k: [usize; 2],
    pub single: [Vec<bool>; 2],
    pub neighbors: [Vec<Vec<usize>>; 2],
    pub cols: [Vec<u32>; 2],
}
impl Graph {
    pub fn from(t: &TensorF2, g: &Grid) -> Self {
        let dirs: [Vec<_>; 2] = std::array::from_fn(|a| directions(t.dims[a], g.masks[a]));
        let cols = std::array::from_fn(|a| {
            let m = t.contraction(1 - a, g.masks[1 - a]);
            (0..t.dims[2])
                .map(|j| {
                    m.iter()
                        .enumerate()
                        .fold(0, |x, (i, v)| x | (((v >> j) & 1) << i))
                })
                .collect::<Vec<_>>()
        });
        let k = std::array::from_fn(|a| rank(cols[1 - a].iter().copied()));
        let live = dirs.each_ref().map(|d| vec![true; d.len()]);
        let neighbors: [Vec<Vec<usize>>; 2] = std::array::from_fn(|a| {
            (0..dirs[a].len())
                .map(|i| {
                    (0..dirs[1 - a].len())
                        .filter(|&j| {
                            g.cells[if a == 0 {
                                i * dirs[1].len() + j
                            } else {
                                j * dirs[1].len() + i
                            }]
                            .is_none()
                        })
                        .collect()
                })
                .collect()
        });
        let single = std::array::from_fn(|a| {
            neighbors[a]
                .iter()
                .map(|n| n.len() < dirs[1 - a].len())
                .collect()
        });
        let mut x = Self {
            dirs,
            live,
            k,
            single,
            neighbors,
            cols,
        };
        for &(a, i) in &g.removals {
            x.live[a as usize][i as usize] = false
        }
        x
    }
    pub fn contains(&self, a: usize, i: usize) -> bool {
        rank(self.cols[a].iter().copied().chain([self.dirs[a][i]])) == self.k[1 - a]
    }
    pub fn capacity(&self, a: usize) -> Option<usize> {
        let mut n = 0;
        for (i, &on) in self.live[a].iter().enumerate() {
            if on {
                if !self.single[a][i] {
                    return None;
                }
                n += 1
            }
        }
        Some(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> TensorF2 {
        let mut t = TensorF2::zero([4, 5, 6]);
        for i in 0..6 {
            t.add([1 << (i % 4), 1 << (i % 5), 1 << i]);
        }
        t
    }

    #[test]
    fn root_and_frontier_grids_respect_the_node_slice() {
        let mut s = NodeState::new(sample(), 12);
        let mut b = Budget::new(14_000, std::time::Duration::from_secs(3));
        // 128 cells, 105 factor pairs and 16 label combinations per cell (= 15,488 > 14,000).
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Skip
        );
        assert!(matches!(
            dispatch(&MixedGrid, &mut s, EventMask::ROOT, &b),
            Open
        ));
        assert!(s.grid.is_none());
        assert_eq!(b.stats.calls[RuleId::MixedGrid as usize].load(Relaxed), 0);
        assert_eq!(b.stats.cells.load(Relaxed), 0);

        b.frontier = true;
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Skip
        );

        // The same slice accommodates a tighter cap with one label.
        s.reset(sample(), 8);
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::CAP, &b),
            Applicability::Run
        );
        s.reset(sample(), 12);
        b.nodes = 128 * (105 + 16);
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Run
        );
        b.frontier = false;
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Run
        );
    }

    #[test]
    fn mm234_cap19_root_does_not_starve_in_mixed_grid() {
        let t = generate::mm(2, 3, 4).unwrap().permute([0, 2, 1]);
        let mut s = NodeState::new(t, 19);
        let b = Budget::new(500_000, std::time::Duration::from_secs(2));
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Skip
        );
        assert!(matches!(
            dispatch(&MixedGrid, &mut s, EventMask::ROOT, &b),
            Open
        ));
        assert_eq!(b.stats.calls[RuleId::MixedGrid as usize].load(Relaxed), 0);
        assert!(!b.expired());
        // Even if apply() is invoked directly with a large budget, the initial
        // row sample exits promptly when no cell closes.
        let started = std::time::Instant::now();
        let mut s = NodeState::new(generate::mm(2, 3, 4).unwrap().permute([0, 2, 1]), 19);
        let big = Budget::new(20_000_000, std::time::Duration::from_secs(2));
        assert!(matches!(MixedGrid.apply(&mut s, big), Open));
        assert!(
            started.elapsed() < std::time::Duration::from_secs(1),
            "root MixedGrid took {:?}",
            started.elapsed()
        );
    }

    #[test]
    fn coordinate_models_make_a_frontier_grid_unproductive() {
        // Use a shape whose cap is still inside the grid probe window.
        let mut t = sample();
        t.dims[2] += 1;
        let s = NodeState::new(t, 14);
        assert_eq!(MixedGrid.probe(&s, EventMask::ROOT), Applicability::Run);
        assert!(!MixedGrid::within_slice(&s, usize::MAX));
    }

    #[test]
    fn direct_cell_rank_matches_the_checkers_quotient() {
        let t = sample();
        for x in 1..1 << t.dims[0] {
            let row = t.quotient(0, x);
            for y in 1..1 << t.dims[1] {
                let expected = row.quotient(1, y).support(2).len();
                for cap in 0..=t.dims[2] {
                    assert_eq!(MixedGrid::flat_excludes(&row, y, cap), expected > cap);
                }
            }
        }
    }

    fn alternating_sum() -> TensorF2 {
        // Alternating 3×3 matrices plus six scalar blocks. Every output
        // basis slice has rank at most two, so the span cut cannot close.
        let mut t = TensorF2::zero([9, 9, 9]);
        for (i, j, k) in [(0, 1, 2), (1, 2, 0), (2, 0, 1)] {
            t.add([1 << i, 1 << j, 1 << k]);
            t.add([1 << j, 1 << i, 1 << k]);
        }
        for i in 3..9 {
            t.add([1 << i; 3]);
        }
        assert_eq!(t.ranks(), t.dims);
        assert_eq!(sudriter_cert::low_span(&t, 10), Some(9));
        t
    }

    fn check_flat_proof(t: TensorF2, cap: usize, cells: usize, frontier: bool) {
        let mut s = NodeState::new(t, cap);
        let mut b = Budget::new(cells, std::time::Duration::from_secs(30));
        b.frontier = frontier;
        assert_eq!(
            MixedGrid.probe_with_budget(&s, EventMask::ROOT, &b.limited(cells - 1)),
            Applicability::Skip
        );
        let Excluded(p) = dispatch(&MixedGrid, &mut s, EventMask::ROOT, &b) else {
            panic!("expected a grid contradiction");
        };
        assert!(matches!(&p, Step::Grid(g) if g.cells.len() == cells));
        assert_eq!(b.stats.cells.load(Relaxed), cells as u64);
        let (bytes, _) = sudriter_cert::encode(&s.tensor, s.cap, &p).unwrap();
        sudriter_cert::verify_bytes(&s.tensor, s.cap, &bytes).unwrap();
    }

    #[test]
    fn largest_grid_closes_a_case_with_full_low_rank_span() {
        check_flat_proof(alternating_sum(), 10, 65_536, false);
    }

    #[test]
    fn projected_grid_fits_a_tight_frontier_slice() {
        let t = alternating_sum().quotient(0, 1 << 8);
        check_flat_proof(t, 9, 32_768, true);
    }

    #[test]
    fn full_live_direction_span_does_not_close_a_model() {
        let mut t = TensorF2::zero([9, 9, 9]);
        for i in 0..9 {
            t.add([1 << i; 3]);
        }
        let mut s = NodeState::new(t, 10);
        let b = Budget::new(70_000, std::time::Duration::from_secs(5));
        assert!(matches!(
            dispatch(&MixedGrid, &mut s, EventMask::ROOT, &b),
            Open
        ));
        assert_eq!(b.stats.cells.load(Relaxed), 0);
    }
}
