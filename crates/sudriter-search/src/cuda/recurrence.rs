//! Compare current endpoints only within a single resident warp and window.
use super::*;
use crate::analysis::WalkCounts;
use std::collections::VecDeque;

// See device/walk.rs: bits 0..1 choose the plateau, 2..3 the slack,
// 4..5 the policy, and 6 enables bursts. A balanced subset covers every
// (policy, plateau, burst) combination and all four slacks per policy.
const BLOCK: usize = 128;
fn tracked(i: usize) -> bool {
    let plateau = i & 3;
    let slack = (i >> 2) & 3;
    let policy = (i >> 4) & 3;
    slack == (plateau + policy) % 4
}

const LOOKBACK: usize = 8;

#[derive(Default)]
pub(super) struct Trails(Vec<VecDeque<Vec<Term>>>);

impl Trails {
    pub fn reset(&mut self, range: std::ops::Range<usize>) {
        for t in self.0.iter_mut().take(range.end).skip(range.start) {
            t.clear();
        }
    }

    fn observe(&mut self, i: usize, mut terms: Vec<Term>, counts: &mut WalkCounts) {
        terms.sort_unstable();
        let trail = &mut self.0[i];
        if let Some(last) = trail.front() {
            counts.comparisons += 1;
            if last == &terms {
                counts.unchanged += 1;
            } else if trail.contains(&terms) {
                counts.returns += 1;
                if trail.get(1) == Some(&terms) {
                    counts.aba += 1;
                    if trail.get(2) == Some(last) && trail.get(3) == Some(&terms) {
                        counts.ababa += 1;
                    }
                }
            }
        }
        if trail.len() == LOOKBACK {
            trail.pop_back();
        }
        trail.push_front(terms);
    }
}

impl Population {
    pub(super) fn trace_endpoints(
        &mut self,
        stream: &Arc<CudaStream>,
        guide: &crate::analysis::Guide,
    ) -> Result<()> {
        // One contiguous transfer, sampling 32 of 128 warps. Their complement
        // is constant until replacement, so comparing the window suffices.
        let stride = self.width * 3;
        let n = BLOCK.min(self.records.len() / RECORD);
        let rows = stream.clone_dtoh(&self.current.slice(..n * stride))?;
        self.trails.0.resize_with(n, VecDeque::new);
        let mut counts = WalkCounts::default();
        for (i, row) in rows.chunks_exact(stride).enumerate() {
            if !tracked(i) {
                continue;
            }
            let terms = unpack(row, self.records[i * RECORD] as usize)?;
            self.trails.observe(i, terms, &mut counts);
        }
        guide.add_walks(counts);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn coverage_includes_all_policies_and_bursts() {
        let probes: Vec<_> = (0..BLOCK).filter(|&i| tracked(i)).collect();
        assert_eq!(probes.len(), 32);
        for cohort in probes.chunks_exact(4) {
            assert_eq!(cohort.iter().fold(0, |bits, i| bits | (1 << (i & 3))), 15);
            assert_eq!(
                cohort
                    .iter()
                    .fold(0, |bits, i| bits | (1 << ((i >> 2) & 3))),
                15
            );
        }
    }

    #[test]
    fn returns_are_local_to_a_warp_and_do_not_cross_restarts() {
        let mut trails = Trails(vec![VecDeque::new(); 2]);
        let mut c = WalkCounts::default();
        let a = vec![[1, 1, 1], [2, 1, 1]];
        let b = vec![[3, 1, 1]];
        for v in [&a, &b, &a, &b, &a] {
            trails.observe(0, v.clone(), &mut c);
        }
        trails.observe(0, vec![a[1], a[0]], &mut c);
        trails.observe(1, b.clone(), &mut c);
        trails.reset(0..1);
        trails.observe(0, b.clone(), &mut c);
        trails.observe(1, a.clone(), &mut c);
        assert_eq!(
            (c.comparisons, c.unchanged, c.returns, c.aba, c.ababa),
            (6, 1, 3, 3, 1)
        );
        for n in 4..15 {
            trails.observe(1, vec![[n, 1, 1]], &mut c);
        }
        trails.observe(1, b, &mut c);
        assert_eq!(c.returns, 3);
    }
}
