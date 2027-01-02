use super::*;
/// Integer dual of the contraction capacity constraints. A uniform
/// nonzero mask family charges every nonzero vector exactly 2^(n-1).
pub struct Capacity;

impl NodeState {
    /// Rebuild the uniform mask family in the input coordinates. A partial
    /// bound can narrow the reported interval but never decides the target.
    pub fn checked_capacity_lower_proof(&self) -> Option<(usize, Step)> {
        let (bound, axis) = self.capacity_hint?;
        if bound <= *self.ranks().iter().max()? {
            return None;
        }
        let masks = (1..1 << self.tensor.dims[axis]).map(|h| (h, 1)).collect();
        let step = Step::Dual(axis as u8, masks);
        sudriter_cert::verify(&self.tensor, bound - 1, &step).ok()?;
        Some((bound, step))
    }
    pub fn checked_capacity_lower(&self) -> Option<usize> {
        self.checked_capacity_lower_proof().map(|(bound, _)| bound)
    }
}

// Every nonzero mask is active on 2^(n−1) directions. Thus the maximum
// dual load is at least half the total weight, even for nonuniform prices.
// A rank bound per contraction at most cap/2 cannot give a strict cut here.
fn can_exclude(dims: [usize; 3], axis: usize, cap: usize) -> bool {
    dims[axis] <= 10 && 2 * dims[(axis + 1) % 3].min(dims[(axis + 2) % 3]) > cap
}

impl Rule for Capacity {
    fn id(&self) -> RuleId {
        RuleId::Capacity
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && s.tensor.dims.iter().any(|&n| n <= 10))
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        app(self.probe(s, e) == Applicability::Run
            && (!b.frontier || (0..3).any(|a| can_exclude(s.tensor.dims, a, s.cap))))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..3 {
            let n = s.tensor.dims[a];
            if (b.frontier && !can_exclude(s.tensor.dims, a, s.cap)) || n > 10 || b.expired() {
                continue;
            }
            let rows = (1..1 << n)
                .map(|h| (h, rank(s.tensor.contraction(a, h))))
                .collect::<Vec<_>>();
            let mut total = rows.iter().map(|x| x.1).sum::<usize>();
            let bound = total.div_ceil(1 << (n - 1));
            if bound > s.cap {
                return Excluded(Step::Dual(
                    a as u8,
                    rows.into_iter().map(|(h, _)| (h, 1)).collect(),
                ));
            }
            if s.capacity_hint.is_none_or(|(old, _)| old < bound) {
                s.capacity_hint = Some((bound, a));
            }
            if n > 7 {
                continue;
            }
            // Integer coordinate ascent on a nonuniform dual, keeping only
            // improvements. The checker recomputes both sides from the final vector.
            let mut w = vec![1u16; rows.len()];
            let mut cost = vec![1usize << (n - 1); 1 << n];
            for _ in 0..1 {
                let mut order: Vec<_> = (0..rows.len()).collect();
                order.sort_unstable_by_key(|&i| rows[i].1);
                for &i in &order {
                    let (h, r) = rows[i];
                    if w[i] == 0 || r >= s.cap.div_ceil(2) {
                        continue;
                    }
                    w[i] -= 1;
                    total -= r;
                    for (x, v) in cost.iter_mut().enumerate().skip(1) {
                        *v -= parity(x as u32, h) as usize
                    }
                    if total > s.cap * cost[1..].iter().max().unwrap() {
                        return Excluded(Step::Dual(
                            a as u8,
                            rows.iter()
                                .zip(w)
                                .filter_map(|(&(h, _), v)| (v > 0).then_some((h, v)))
                                .collect(),
                        ));
                    }
                }
            }
        }
        Open
    }
}

impl Capacity {
    // Enumerate a small subspace of the full dual, never all 2^n masks.
    // The generator is deterministic so an interrupted run can recheck its
    // lower bound without trusting saved metadata.
    pub fn projected(t: &wide::Tensor, axis: usize) -> Option<(usize, Step)> {
        let n = t.dims[axis];
        let k = n.min(6);
        let mut state = 0x9e3779b97f4a7c15u128;
        let mut masks = Vec::with_capacity(k);
        for _ in 0..128 {
            state ^= state << 23;
            state ^= state >> 17;
            state ^= state << 26;
            let h = state & (u128::MAX >> (128 - n));
            if wide::rank(masks.iter().copied().chain([h])) > masks.len() {
                masks.push(h);
            }
            if masks.len() == k {
                break;
            }
        }
        if masks.len() != k {
            return None;
        }
        let mut total = 0usize;
        let mut h = 0;
        for i in 1..1usize << k {
            h ^= masks[i.trailing_zeros() as usize];
            total += wide::rank(t.contraction(axis, h));
        }
        let bound = total.div_ceil(1 << (k - 1));
        Some((bound, Step::SubspaceDual(axis as u8, masks)))
    }
}
