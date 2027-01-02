//! Optional constructive hints. No proof rule reads this data.
mod motion;
use crate::rng::Rng;
use anyhow::{Result, ensure};
#[cfg(feature = "cuda")]
pub(crate) use motion::WalkCounts;
use serde::Serialize;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::{
    sync::{Mutex, OnceLock},
    time::Instant,
};
use sudriter_core::wide;

pub struct Guide {
    pub seed: Vec<wide::Term>,
    // Sorted by rank, then by mask. A separate prefix per axis avoids
    // drowning short modes in the many more directions of a long mode.
    axes: [Vec<(u128, u8)>; 3],
    low: [usize; 3],
    families: [Vec<Vec<u128>>; 3],
    latest: Mutex<motion::Tracker>,
    baseline: Mutex<motion::Baseline>,
    terminal: OnceLock<Option<Profile>>,
    cpu_residuals: AtomicU64,
    cuda_windows: AtomicU64,
    sat_windows: AtomicU64,
}

#[derive(Serialize)]
pub struct Stats {
    seed_terms: usize,
    cpu_residuals: u64,
    cuda_windows: u64,
    sat_windows: u64,
}

#[derive(Clone)]
struct Sample {
    terms: Vec<wide::Term>,
    since: Instant,
}

#[derive(Clone, Default, Serialize)]
pub struct Profile {
    sample_terms: usize,
    plateau_s: f64,
    profiled: usize,
    tight: usize,
    one_extra: usize,
    two_extra: usize,
    tight_a: usize,
    tight_b: usize,
    tight_c: usize,
    minimum_masks: usize,
    minimum_tight: usize,
    minimum_one_extra: usize,
    observations: u64,
    unique_structures: Option<usize>,
    new_per_min: Option<f64>,
    revisit_pct: Option<f64>,
    distance_from_start: usize,
    changed_masks: Option<usize>,
    walk_comparisons: u64,
    walk_unchanged: u64,
    walk_returns: u64,
    walk_aba: u64,
    walk_ababa: u64,
    interval_comparisons: u64,
    interval_observations: u64,
    same_pct: Option<f64>,
    return_pct: Option<f64>,
    aba_pct: Option<f64>,
    ababa_pct: Option<f64>,
}

impl Guide {
    pub fn new(
        t: &wide::Tensor,
        seed: Vec<wide::Term>,
        mut axes: [Vec<(u128, u8)>; 3],
        families: [Vec<Vec<u128>>; 3],
    ) -> Result<Self> {
        ensure!(t.verified(&seed), "invalid analysis decomposition");
        let mut low = [0; 3];
        for (i, rows) in axes.iter_mut().enumerate() {
            ensure!(
                rows.iter().all(|&(h, r)| wide::valid(h, t.dims[i])
                    && usize::from(r) <= t.dims[(i + 1) % 3].min(t.dims[(i + 2) % 3])),
                "invalid analysis direction"
            );
            rows.retain(|&(_, r)| r != 0);
            rows.sort_unstable_by_key(|&(h, r)| (r, h));
            low[i] = rows
                .first()
                .map_or(0, |first| rows.partition_point(|x| x.1 == first.1));
            ensure!(
                families[i].iter().all(|group| group.len() >= 2
                    && group
                        .iter()
                        .all(|h| rows[..low[i]].binary_search_by_key(h, |x| x.0).is_ok())),
                "invalid minimum-rank support family"
            );
        }
        Ok(Self {
            seed,
            low,
            axes,
            families,
            latest: Mutex::default(),
            baseline: Mutex::default(),
            terminal: OnceLock::new(),
            cpu_residuals: AtomicU64::new(0),
            cuda_windows: AtomicU64::new(0),
            sat_windows: AtomicU64::new(0),
        })
    }

    pub fn stats(&self) -> Stats {
        Stats {
            seed_terms: self.seed.len(),
            cpu_residuals: self.cpu_residuals.load(Relaxed),
            cuda_windows: self.cuda_windows.load(Relaxed),
            sat_windows: self.sat_windows.load(Relaxed),
        }
    }

    /// Sample verified decompositions of the original tensor only. Keeping
    /// the latest tie lets the dashboard show motion at constant rank.
    pub fn observe<W: Copy + Into<u128>>(&self, terms: &[[W; 3]]) {
        self.record(terms, false);
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn observe_cuda(&self, terms: &[crate::Term]) {
        self.record(terms, true);
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn add_walks(&self, batch: WalkCounts) {
        self.latest.lock().unwrap().add_walks(batch);
    }

    fn record<W: Copy + Into<u128>>(&self, terms: &[[W; 3]], include_ties: bool) {
        let mut current = self.latest.lock().unwrap();
        let since = match current.sample.as_ref() {
            Some(s) if s.terms.len() < terms.len() => return,
            // Re-publishing the seed at each boundary is not a GPU visit.
            Some(s) if s.terms.len() == terms.len() && !include_ties => return,
            Some(s) if s.terms.len() == terms.len() => s.since,
            _ => Instant::now(),
        };
        current.record(Sample {
            terms: terms.iter().map(|w| w.map(Into::into)).collect(),
            since,
        });
    }

    /// Export the same verified sample as the final profile, after workers stop.
    pub fn sample_terms(&self) -> Option<Vec<wide::Term>> {
        self.latest
            .lock()
            .unwrap()
            .sample
            .as_ref()
            .map(|s| s.terms.clone())
    }

    /// Recompute only at reporting time, outside the sample lock. Bound the
    /// cost for wide inputs and expose the actual sample sizes.
    pub fn profile(&self) -> Option<Profile> {
        if let Some(p) = self.terminal.get() {
            return p.clone();
        }
        let (sample, counts) = self.latest.lock().unwrap().snapshot()?;
        let now = Instant::now();
        let mut activations = motion::Activations::default();
        let mut p = Profile {
            sample_terms: sample.terms.len(),
            plateau_s: sample.since.elapsed().as_secs_f64(),
            ..Profile::default()
        };
        let limit = (1 << 22) / p.sample_terms.max(1);
        let mut per_axis = [0; 3];
        for (axis, rows) in self.axes.iter().enumerate() {
            let factors: Vec<_> = sample.terms.iter().map(|w| w[axis]).collect();
            for (i, &(h, rank)) in rows.iter().take(limit).enumerate() {
                let active = factors
                    .iter()
                    .filter(|&&x| (x & h).count_ones() & 1 != 0)
                    .count();
                activations[axis].push(active as u32);
                let tight = usize::from(active == usize::from(rank));
                let one = usize::from(active == usize::from(rank) + 1);
                p.profiled += 1;
                p.tight += tight;
                per_axis[axis] += tight;
                p.one_extra += one;
                p.two_extra += usize::from(active == usize::from(rank) + 2);
                if i < self.low[axis] {
                    p.minimum_masks += 1;
                    p.minimum_tight += tight;
                    p.minimum_one_extra += one;
                }
            }
        }
        [p.tight_a, p.tight_b, p.tight_c] = per_axis;
        self.baseline
            .lock()
            .unwrap()
            .update(&mut p, now, counts, activations);
        Some(p)
    }

    // The manifest and the final Visualis measurement share one interval.
    pub fn finish_profile(&self) -> &Option<Profile> {
        self.terminal.get_or_init(|| self.profile())
    }

    /// Pick one active neighbourhood with excess terms. The contraction
    /// rank is only a score. Excess alone does not imply a removable term.
    fn choose<W: Copy + Into<u128>>(
        &self,
        terms: &[[W; 3]],
        take: usize,
        rng: &mut Rng,
    ) -> Option<Vec<usize>> {
        if terms.len() <= take || rng.below(3) != 0 {
            return None;
        }
        let mut winner = None;
        let mut best = 0;
        for _ in 0..8 {
            let axis = rng.below(3);
            let rows = &self.axes[axis];
            if rows.is_empty() {
                continue;
            }
            let groups = &self.families[axis];
            let (h, rank, partner) = if !groups.is_empty() && rng.coin() {
                let group = &groups[rng.below(groups.len())];
                let i = rng.below(group.len());
                let j = (i + 1 + rng.below(group.len() - 1)) % group.len();
                (group[i], rows[0].1, Some(group[j]))
            } else {
                let n = if rng.coin() {
                    self.low[axis]
                } else {
                    rows.len()
                };
                let (h, r) = rows[rng.below(n)];
                (h, r, None)
            };
            let count = terms
                .iter()
                .filter(|w| (w[axis].into() & h).count_ones() & 1 != 0)
                .count();
            let excess = count.saturating_sub(usize::from(rank));
            if excess > best {
                best = excess;
                winner = Some((axis, h, partner));
            }
        }
        let (axis, h, partner) = winner?;
        let active = |i: usize, mask: u128| (terms[i][axis].into() & mask).count_ones() & 1 != 0;
        let mut indices: Vec<_> = (0..terms.len()).filter(|&i| active(i, h)).collect();
        // Prefer shared activations of two masks with a common row or column
        // space. The caller fills the rest using its normal neighbourhood.
        if let Some(other) = partner {
            let shared: Vec<_> = indices
                .iter()
                .copied()
                .filter(|&i| active(i, other))
                .collect();
            if !shared.is_empty() {
                indices = shared;
            }
        }
        for i in 0..take.min(indices.len()) {
            let j = i + rng.below(indices.len() - i);
            indices.swap(i, j);
        }
        indices.truncate(take);
        Some(indices)
    }

    pub(crate) fn residual(&self, terms: &[crate::Term], rng: &mut Rng) -> Option<usize> {
        let i = self.choose(terms, 1, rng)?[0];
        self.cpu_residuals.fetch_add(1, Relaxed);
        Some(i)
    }

    #[cfg(any(feature = "cuda", test))]
    pub(crate) fn window<W: Copy + Into<u128>>(
        &self,
        terms: &[[W; 3]],
        k: usize,
        rng: &mut Rng,
        sat: bool,
    ) -> Option<Vec<usize>> {
        // Keep room for the SAT neighbourhood's usual span minimization.
        let indices = self.choose(terms, if sat { k.div_ceil(2) } else { k }, rng)?;
        if sat {
            self.sat_windows.fetch_add(1, Relaxed);
        } else {
            self.cuda_windows.fetch_add(1, Relaxed);
        }
        Some(indices)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn novelty_ignores_term_order_but_compares_masks_individually() {
        let t = wide::Tensor {
            dims: [2, 1, 1],
            bits: vec![1, 1],
        };
        let g = Guide::new(
            &t,
            t.terms(),
            [vec![(1, 1), (2, 1)], vec![], vec![]],
            Default::default(),
        )
        .unwrap();
        // Both models have one tight mask, on opposite coordinates.
        let a: Vec<wide::Term> = vec![[1, 1, 1], [2, 1, 1], [2, 1, 1], [2, 1, 1]];
        let b: Vec<wide::Term> = vec![[2, 1, 1], [1, 1, 1], [1, 1, 1], [1, 1, 1]];
        assert!(t.verified(&a) && t.verified(&b));
        g.observe(&a);
        g.observe(&a);
        let p = g.profile().unwrap();
        assert_eq!(
            (
                p.observations,
                p.unique_structures,
                p.tight,
                p.changed_masks
            ),
            (1, Some(1), 1, None)
        );
        g.record(&[a[2], a[1], a[0], a[3]], true);
        g.record(&b, true);
        let p = g.profile().unwrap();
        assert_eq!(
            (p.observations, p.unique_structures, p.tight),
            (3, Some(2), 1)
        );
        assert_eq!(
            (p.distance_from_start, p.changed_masks, p.revisit_pct),
            (2, Some(2), Some(50.))
        );
        g.record(&a, true);
        let p = g.finish_profile().as_ref().unwrap();
        assert_eq!(
            (p.distance_from_start, p.changed_masks, p.revisit_pct),
            (0, Some(2), Some(100.))
        );
        assert_eq!(g.profile().unwrap().changed_masks, Some(2));
        assert_eq!(p.return_pct, None);
    }

    #[test]
    fn guided_selection_uses_shared_activations_and_retains_random_exploration() {
        let t = wide::Tensor {
            dims: [2, 1, 1],
            bits: vec![1, 1],
        };
        let guide = Guide::new(
            &t,
            t.terms(),
            [vec![(1, 1), (2, 1)], vec![], vec![]],
            [vec![vec![1, 2]], vec![], vec![]],
        )
        .unwrap();
        let terms: Vec<crate::Term> = vec![[1, 1, 1], [2, 1, 1], [3, 1, 1], [3, 1, 1]];
        let mut rng = Rng::new(1);
        let mut shared = 0;
        for _ in 0..128 {
            if let Some(window) = guide.window(&terms, 2, &mut rng, false) {
                assert_eq!(window.len(), 2);
                assert_ne!(window[0], window[1]);
                if window.iter().all(|&i| i >= 2) {
                    shared += 1;
                }
            }
        }
        let stats = guide.stats();
        assert!(shared > 0 && stats.cuda_windows > 0 && stats.cuda_windows < 128);
        // The last two identical terms cancel. The tensor stays the same
        // but the active count drops from three to one for both masks.
        let expanded: Vec<_> = terms.iter().map(|w| w.map(u128::from)).collect();
        assert!(t.verified(&expanded));
        let reduced = t.terms();
        guide.observe(&expanded);
        assert_eq!(guide.profile().unwrap().tight, 0);
        guide.observe(&reduced);
        guide.observe(&expanded);
        let p = guide.profile().unwrap();
        assert_eq!(
            (p.sample_terms, p.profiled, p.minimum_tight, p.tight),
            (2, 2, 2, 2)
        );
        for _ in 0..128 {
            assert!(guide.choose(&reduced, 1, &mut rng).is_none());
        }
    }
}
