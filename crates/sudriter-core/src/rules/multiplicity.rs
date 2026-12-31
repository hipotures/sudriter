use super::*;
use sudriter_cert::{Multiplicity as Proof, image, quotient_map};

pub struct Multiplicity;
fn price(t: &TensorF2, r: usize, units: &[(u32, Step)]) -> Option<Proof> {
    let n = 1 << t.dims[0];
    let known = units.iter().fold(0u64, |z, (x, _)| z | (1 << x));
    let mut ranked = (1..n)
        .map(|h| (rank(t.contraction(0, h)), h))
        .collect::<Vec<_>>();
    ranked.sort_unstable_by(|a, b| b.cmp(a));
    let mut load = [0usize; 64];
    let mut score = 0;
    for (i, &(k, h)) in ranked.iter().enumerate() {
        if k == 0 {
            break;
        }
        score += k;
        for x in 1..n {
            load[x as usize] += parity(x, h) as usize
        }
        if ranked.get(i + 1).is_some_and(|p| p.0 == k) {
            continue;
        }
        for price in 0..=i + 1 {
            let mut cost = price * r;
            let mut need = 0u64;
            for x in 1..n {
                if load[x as usize] > price {
                    cost += load[x as usize] - price;
                    need |= 1 << x;
                }
            }
            if cost < score && need & !known == 0 {
                return Some(Proof {
                    units: units
                        .iter()
                        .filter(|(x, _)| need >> x & 1 == 1)
                        .cloned()
                        .collect(),
                    conflicts: vec![],
                    masks: ranked[..=i].iter().map(|p| p.1).collect(),
                    price,
                });
            }
        }
    }
    None
}
impl Rule for Multiplicity {
    fn id(&self) -> RuleId {
        RuleId::Multiplicity
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (3..=4).contains(&s.tensor.dims[0]) && s.cap >= 2)
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let t = &s.tensor;
        let (a, r) = (t.dims[0], s.cap);
        if !t.bits.iter().any(|&v| v != 0) {
            return Open;
        }
        let n = 1u32 << a;
        let mut units = vec![];
        let mut pending = vec![];
        for x in 1..n {
            let mut child = NodeState::new(t.quotient(0, x), r - 2);
            if let Excluded(p) = dispatch(&flag::Flag, &mut child, EventMask::ROOT, &b) {
                units.push((x, p));
            } else {
                pending.push(x);
            }
        }
        if let Some(p) = price(t, r, &units) {
            return Excluded(Step::Multiplicity(Box::new(p)));
        }
        let small = b.limited(400_000);
        for x in pending {
            if b.expired() {
                return Open;
            }
            if let Excluded(p) = leaf(&mut NodeState::new(t.quotient(0, x), r - 2), &small) {
                units.push((x, p));
            }
        }
        if let Some(p) = price(t, r, &units) {
            return Excluded(Step::Multiplicity(Box::new(p)));
        }
        if units.len() + 1 != n as usize {
            return Open;
        }
        // A nonempty decomposition now needs exactly r distinct directions.
        let mut conflicts = vec![];
        let mut available = vec![n as usize - 1; n as usize];
        for x in 1..n {
            let q = t.quotient(0, x);
            let map = quotient_map(a, x);
            for y in x + 1..n {
                if b.expired() {
                    return Open;
                }
                if available[x as usize] < r && available[y as usize] < r {
                    continue;
                }
                let mut pair = NodeState::new(q.quotient(0, image(&map, y)), r - 2);
                if let Excluded(p) = leaf(&mut pair, &small) {
                    conflicts.push((x, y, p));
                    available[x as usize] -= 1;
                    available[y as usize] -= 1;
                }
            }
            if available[1..].iter().filter(|&&m| m >= r).count() < r {
                return Excluded(Step::Multiplicity(Box::new(Proof {
                    units,
                    conflicts,
                    masks: vec![],
                    price: 0,
                })));
            }
        }
        Open
    }
}
