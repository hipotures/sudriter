use super::*;
pub struct Tight;
impl Rule for Tight {
    fn id(&self) -> RuleId {
        RuleId::Tight
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::GRID) && s.grid.is_some())
    }
    fn apply(&self, s: &mut NodeState, _: Budget) -> RuleOutcome {
        let g = s.grid.as_mut().unwrap();
        let v = mixed_grid::Graph::from(&s.tensor, g);
        for a in 0..2 {
            let b = 1 - a;
            if v.capacity(a) != Some(v.k[a])
                || !v.cols[b].iter().any(|&x| parity(x, g.masks[b]) != 0)
            {
                continue;
            }
            if (0..v.dirs[b].len()).all(|i| !v.live[b][i] || !v.contains(b, i)) {
                g.conflict = (a + 2) as u8;
                return Excluded(Step::Grid(s.grid.take().unwrap()));
            }
        }
        Open
    }
}
