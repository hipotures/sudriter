use super::*;
/// Integer dual of the contraction capacity constraints. A uniform
/// nonzero mask family charges every nonzero vector exactly 2^(n-1).
pub struct Capacity;
impl Rule for Capacity {
    fn id(&self) -> RuleId {
        RuleId::Capacity
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && s.tensor.dims.iter().any(|&n| n <= 10))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..3 {
            let n = s.tensor.dims[a];
            if n > 10 || b.expired() {
                continue;
            }
            let rows = (1..1 << n)
                .map(|h| (h, rank(s.tensor.contraction(a, h))))
                .collect::<Vec<_>>();
            let mut total = rows.iter().map(|x| x.1).sum::<usize>();
            if total > s.cap * (1 << (n - 1)) {
                return Excluded(Step::Dual(
                    a as u8,
                    rows.into_iter().map(|(h, _)| (h, 1)).collect(),
                ));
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
