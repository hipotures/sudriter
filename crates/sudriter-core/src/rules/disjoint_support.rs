use super::*;
use sudriter_cert::{
    disjoint_support::{Witness, restriction},
    inverse_triple::oriented,
};
pub struct DisjointSupport;
fn possible(d: [usize; 3], a: usize, r: usize) -> bool {
    d[a] <= 10 && r >= *d.iter().max().unwrap() && r < 2 * (d[(a + 1) % 3].min(d[(a + 2) % 3]) + 1)
}

fn section(q: TensorF2, side: usize) -> u8 {
    let n = q.dims[side];
    let total: usize = (1..1 << n).map(|h| rank(q.contraction(side, h))).sum();
    total
        .div_ceil(1 << (n - 1))
        .max(*q.ranks().iter().max().unwrap()) as u8
}
pub(super) fn seek(t: &TensorF2, r: usize, b: &Budget) -> Option<Witness> {
    let [n, l, k] = t.dims;
    let mut remaining = 0;
    let mut rows = Vec::with_capacity((1 << n) - 1);
    for h in 1..1 << n {
        if h % 64 == 0 && b.expired() {
            return None;
        }
        let m = t.contraction(0, h);
        let d = rank(m.iter().copied());
        if d == 0 {
            return None;
        }
        let potential = d + usize::from(d < l) + usize::from(d < k);
        remaining += potential;
        rows.push((d, potential, m));
    }
    let target = r << (n - 1);
    let mut need = 0;
    let mut outside = vec![[0, 0]; rows.len()];
    for (i, (d, max, m)) in rows.into_iter().enumerate() {
        if remaining + need <= target || b.expired() {
            return None;
        }
        remaining -= max;
        let [x, y] = [1, 2].map(|side| restriction(t, &m, side).map_or(0, |q| section(q, side)));
        let extra = if d + usize::from(x.max(y)) <= r {
            0
        } else if d + 1 + usize::from(x.min(y)) <= r {
            1
        } else {
            2
        };
        if extra > 0 {
            outside[i] = [x, y];
        }
        need += d + extra;
    }
    (need > target).then_some(Witness { outside })
}
impl Rule for DisjointSupport {
    fn id(&self) -> RuleId {
        RuleId::DisjointSupport
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| possible(s.tensor().dims, a, s.cap())))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..3 {
            if possible(s.tensor().dims, a, s.cap())
                && let Some(w) = seek(&oriented(s.tensor(), a), s.cap(), &b)
            {
                return Excluded(Step::DisjointSupport(a as u8, Box::new(w)));
            }
        }
        Open
    }
}
