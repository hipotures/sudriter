use super::*;
pub struct Profile;
impl Rule for Profile {
    fn id(&self) -> RuleId {
        RuleId::Profile
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::GRID) && s.grid.is_some())
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let a = dispatch(&cross::Cross, s, EventMask::GRID, &b);
        let a = if matches!(a, Open) {
            dispatch(&tight::Tight, s, EventMask::GRID, &b)
        } else {
            a
        };
        if b.optimized
            && let Excluded(Step::Grid(mut g)) = a
        {
            minimize(&s.tensor, &mut g);
            return Excluded(Step::Grid(g));
        }
        a
    }
}
/// Keep one multiplicity witness per direction, then buy just enough
/// edges to justify each deletion against the then-live opposite side.
fn minimize(t: &TensorF2, g: &mut Grid) {
    let mut graph = mixed_grid::Graph::from(t, g);
    let costs: Vec<usize> = g
        .cells
        .iter()
        .map(|p| match p {
            None => usize::MAX,
            Some(Step::Labels(v) | Step::Four(v)) => v.len() + 2,
            Some(_) => 1,
        })
        .collect();
    let mut keep = vec![false; costs.len()];
    let n = graph.dirs[1].len();
    let index = |a: usize, i: usize, j: usize| if a == 0 { i * n + j } else { j * n + i };
    for a in 0..2 {
        graph.live[a].fill(true);
        for i in 0..graph.dirs[a].len() {
            if let Some(k) = (0..graph.dirs[1 - a].len())
                .map(|j| index(a, i, j))
                .min_by_key(|&k| costs[k])
                && costs[k] != usize::MAX
            {
                keep[k] = true
            }
        }
    }
    let mut available = vec![];
    for &(ax, id) in &g.removals {
        let a = ax as usize;
        let i = id as usize;
        let b = 1 - a;
        available.clear();
        let mut total = 0usize;
        for (j, &alive) in graph.live[b].iter().enumerate() {
            if alive {
                let k = index(a, i, j);
                if keep[k] {
                    continue;
                }
                total += 1;
                if costs[k] != usize::MAX {
                    available.push(k)
                }
            }
        }
        available.sort_unstable_by_key(|&k| costs[k]);
        let max = graph.k[b].saturating_sub(if graph.contains(a, i) { 2 } else { 1 });
        for &k in available.iter().take(total.saturating_sub(max)) {
            keep[k] = true
        }
        graph.live[a][i] = false;
    }
    for (c, used) in g.cells.iter_mut().zip(keep) {
        if !used {
            *c = None
        }
    }
}
