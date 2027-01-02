//! Separate unordered, verified candidates from ordered endpoints of one CUDA walk.
use super::*;
use sha2::{Digest, Sha256};
use std::collections::HashSet;

// Bound memory independently of the run duration. When full, stop reporting
// novelty rates rather than mistaking evicted fingerprints for new models.
const MAX_SEEN: usize = 262_144;

#[derive(Default)]
pub(super) struct Tracker {
    pub sample: Option<Sample>,
    seen: HashSet<[u8; 16]>,
    counts: Counts,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Counts {
    observations: u64,
    unique: usize,
    saturated: bool,
    pub walks: WalkCounts,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct WalkCounts {
    pub comparisons: u64,
    pub unchanged: u64,
    pub returns: u64,
    pub aba: u64,
    pub ababa: u64,
}

impl Tracker {
    pub fn record(&mut self, sample: Sample) {
        self.counts.observations += 1;
        if !self.counts.saturated {
            let mut hash = Sha256::new();
            let mut ordered = sample.terms.clone();
            ordered.sort_unstable();
            for w in &ordered {
                for x in w {
                    hash.update(x.to_le_bytes());
                }
            }
            let key: [u8; 16] = hash.finalize()[..16].try_into().unwrap();
            if self.seen.len() == MAX_SEEN {
                self.counts.saturated = !self.seen.contains(&key);
            } else {
                self.seen.insert(key);
                self.counts.unique = self.seen.len();
            }
        }
        self.sample = Some(sample);
    }

    pub fn snapshot(&self) -> Option<(Sample, Counts)> {
        Some((self.sample.clone()?, self.counts))
    }

    #[cfg(feature = "cuda")]
    pub fn add_walks(&mut self, batch: WalkCounts) {
        let w = &mut self.counts.walks;
        w.comparisons += batch.comparisons;
        w.unchanged += batch.unchanged;
        w.returns += batch.returns;
        w.aba += batch.aba;
        w.ababa += batch.ababa;
    }
}

pub(super) type Activations = [Vec<u32>; 3];

#[derive(Default)]
pub(super) struct Baseline {
    initial: Option<Activations>,
    previous: Option<(Instant, Counts, Activations)>,
}

fn distance(a: &Activations, b: &Activations) -> usize {
    // When the profile grows after a shortening, compare the shared prefix
    // of each axis separately.
    a.iter()
        .zip(b)
        .map(|(x, y)| x.iter().zip(y).filter(|(u, v)| u != v).count())
        .sum()
}

fn percentage(n: u64, total: u64) -> Option<f64> {
    (total > 0).then(|| 100. * n as f64 / total as f64)
}

impl Baseline {
    pub fn update(&mut self, p: &mut Profile, now: Instant, c: Counts, active: Activations) {
        p.observations = c.observations;
        p.unique_structures = (!c.saturated).then_some(c.unique);
        p.walk_comparisons = c.walks.comparisons;
        p.walk_unchanged = c.walks.unchanged;
        p.walk_returns = c.walks.returns;
        p.walk_aba = c.walks.aba;
        p.walk_ababa = c.walks.ababa;
        let start = self.initial.get_or_insert_with(|| active.clone());
        p.distance_from_start = distance(start, &active);
        if let Some((then, prev, last)) = self.previous.take() {
            p.changed_masks = Some(distance(&last, &active));
            let dt = now.duration_since(then).as_secs_f64();
            let observations = c.observations - prev.observations;
            if !c.saturated && dt > 0. {
                let new = (c.unique - prev.unique) as u64;
                p.new_per_min = Some(new as f64 * 60. / dt);
                p.revisit_pct = percentage(observations - new, observations);
            }
            let comparisons = c.walks.comparisons - prev.walks.comparisons;
            p.interval_observations = observations;
            p.interval_comparisons = comparisons;
            p.same_pct = percentage(c.walks.unchanged - prev.walks.unchanged, comparisons);
            p.return_pct = percentage(c.walks.returns - prev.walks.returns, comparisons);
            p.aba_pct = percentage(c.walks.aba - prev.walks.aba, comparisons);
            p.ababa_pct = percentage(c.walks.ababa - prev.walks.ababa, comparisons);
        }
        self.previous = Some((now, c, active));
    }
}
