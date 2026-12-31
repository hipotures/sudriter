use super::*;
/// Lift a quotient model by Gray traversal of its binary fibers.
/// A residual is supported on the kernel and costs its matrix rank.
pub struct Lift;
impl Rule for Lift {
    fn id(&self) -> RuleId {
        RuleId::Lift
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::MODEL) && s.lifted.is_some())
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let Some((x, w)) = s.lifted.take() else {
            return Open;
        };
        let Some((model, _)) = lift(&s.tensor, x, &w, s.cap, &b) else {
            return Open;
        };
        model.map_or(Open, Model)
    }
}
pub fn lift(
    t: &TensorF2,
    x: u32,
    w: &[Term],
    r: usize,
    b: &Budget,
) -> Option<(Option<Vec<Term>>, usize)> {
    if t.dims[0] < 2
        || !valid(x, t.dims[0])
        || w.len() > r
        || w.len() > 32
        || !t.quotient(0, x).verified(w)
    {
        return None;
    }
    let pivot = 1 << x.trailing_zeros();
    let low = pivot - 1;
    let mut v = w.to_vec();
    for p in &mut v {
        p[0] = (p[0] & low) | ((p[0] & !low) << 1)
    }
    let mut rows = t.contraction(0, pivot);
    let mut best = usize::MAX;
    for i in 0..(1u64 << w.len()).min(b.nodes as u64) {
        if i & 63 == 0 && b.expired() {
            break;
        }
        if i != 0 {
            let term = &mut v[i.trailing_zeros() as usize];
            term[0] ^= x;
            for j in ones(term[1]) {
                rows[j] ^= term[2]
            }
        }
        let k = rank(rows.iter().copied());
        best = best.min(k);
        if k + w.len() <= r {
            while let Some(&z) = rows.iter().find(|&&q| q != 0) {
                let m = 1 << z.trailing_zeros();
                let mut y = 0;
                for (j, q) in rows.iter_mut().enumerate() {
                    if *q & m != 0 {
                        *q ^= z;
                        y |= 1 << j
                    }
                }
                v.push([x, y, z]);
            }
            return Some((t.verified(&v).then_some(v), k));
        }
    }
    Some((None, best))
}
