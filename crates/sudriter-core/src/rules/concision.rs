use super::*;
pub struct Concision;
impl Rule for Concision {
    fn id(&self) -> RuleId {
        RuleId::Concision
    }
    fn probe(&self, _: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let t = &s.tensor;
        if s.cap >= t.bits.len() {
            return Model(t.terms());
        }
        for a in [2, 0, 1] {
            let d = t.dims[a];
            if a != 2 && d <= s.cap {
                continue;
            }
            let k = if a == 2 {
                bitops::output_rank(t)
            } else {
                t.support(a).len()
            };
            if k > s.cap {
                return Excluded(Step::Flat(a as u8));
            }
            if k == 0 {
                return Model(vec![]);
            }
            if k < d {
                let map = t
                    .support(a)
                    .into_iter()
                    .map(|x| 1 << x.trailing_zeros())
                    .collect::<Vec<u32>>();
                let mut child = NodeState::new(t.map(a, &map), s.cap);
                if let Excluded(p) = leaf(&mut child, &b) {
                    return Excluded(Step::Project(a as u8, map, Box::new(p)));
                }
            }
        }
        Open
    }
}
