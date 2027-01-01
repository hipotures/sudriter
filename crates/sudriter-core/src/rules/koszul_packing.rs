use super::*;
use sudriter_cert::{inverse_triple::oriented, koszul_packing::Witness};

pub struct KoszulPacking;

fn possible(d: [usize; 3], a: usize, k: usize, r: usize) -> bool {
    let (blocks, cost) = if k == 3 { (3, 2) } else { (10, 6) };
    let b = d[(a + 1) % 3];
    let c = d[(a + 2) % 3];
    d[a] >= k && blocks * b.max(c) <= 128 && r < (blocks * b.min(c)).div_ceil(cost)
}

impl Rule for KoszulPacking {
    fn id(&self) -> RuleId {
        RuleId::KoszulPacking
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && (0..3).any(|a| {
                [3, 5]
                    .into_iter()
                    .any(|k| possible(s.tensor().dims, a, k, s.cap()))
            }))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..3 {
            for k in [3, 5] {
                if !possible(s.tensor().dims, a, k, s.cap()) {
                    continue;
                }
                let t = oriented(s.tensor(), a);
                let n = t.dims[0];
                // Test disjoint coordinate windows plus a trailing full window.
                for start in (0..=n - k).step_by(k).chain((n % k != 0).then_some(n - k)) {
                    if b.expired() {
                        return Open;
                    }
                    let w = Witness {
                        masks: (start..start + k).map(|i| 1 << i).collect(),
                    };
                    if w.lower(&t).is_ok_and(|l| l > s.cap()) {
                        return Excluded(Step::KoszulPacking(a as u8, Box::new(w)));
                    }
                }
            }
        }
        Open
    }
}
