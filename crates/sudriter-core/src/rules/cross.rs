use super::*;
pub struct Cross;
impl Rule for Cross {
    fn id(&self) -> RuleId {
        RuleId::Cross
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::GRID) && s.grid.is_some())
    }
    fn apply(&self, s: &mut NodeState, _: Budget) -> RuleOutcome {
        let g = s.grid.as_mut().unwrap();
        let mut v = mixed_grid::Graph::from(&s.tensor, g);
        loop {
            let start = g.removals.len();
            for a in 0..2 {
                let b = 1 - a;
                'next: for i in 0..v.dirs[a].len() {
                    if !v.live[a][i] {
                        continue;
                    }
                    let mut n = 1;
                    for &j in &v.neighbors[a][i] {
                        if v.live[b][j] {
                            if !v.single[b][j] {
                                continue 'next;
                            }
                            n += 1;
                            if n > v.k[b] {
                                continue 'next;
                            }
                        }
                    }
                    if n < v.k[b] || n == v.k[b] && !v.contains(a, i) {
                        v.live[a][i] = false;
                        g.removals.push((a as u8, i as u16))
                    }
                }
                if v.capacity(a).is_some_and(|n| n < v.k[a]) {
                    g.conflict = a as u8;
                    return Excluded(Step::Grid(s.grid.take().unwrap()));
                }
            }
            if start == g.removals.len() {
                return Open;
            }
        }
    }
}
