use super::*;
use rayon::prelude::*;
pub struct MixedGrid;
impl MixedGrid {
    pub fn eligible([a, b, c]: [usize; 3], cap: Option<usize>) -> bool {
        (2..=9).contains(&a)
            && (2..=9).contains(&b)
            && a + b <= 16
            && cap.is_none_or(|r| (2..=c + 7).contains(&r))
    }
}
impl Rule for MixedGrid {
    fn id(&self) -> RuleId {
        RuleId::MixedGrid
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && Self::eligible(s.tensor.dims, Some(s.cap)))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let t = &s.tensor;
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
        let plans = if b.optimized {
            [first, default, strong]
        } else {
            [default, default, strong]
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
            for limit in [4096, b.nodes] {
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
                grid.cells
                    .par_iter_mut()
                    .enumerate()
                    .with_min_len(4)
                    .for_each(|(i, cell)| {
                        if b.expired() {
                            return;
                        }
                        if cell.is_none() {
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
                if limit >= b.nodes {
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
