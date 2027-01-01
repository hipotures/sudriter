use super::*;
use sudriter_cert::integer_cuts::Witness;

pub struct IntegerCuts;

fn possible(d: [usize; 3], a: usize, r: usize) -> bool {
    (2..=7).contains(&d[a])
        && r >= *d.iter().max().unwrap()
        && r < 2 * d[(a + 1) % 3].min(d[(a + 2) % 3]) + 2
}

// Unit prices on all binary lines. In a plane exactly six of the
// seven lines see any given nonzero linear functional.
fn rounds(t: &TensorF2, a: usize, r: usize, b: &Budget) -> Option<u8> {
    let u = 1usize << t.dims[a];
    let d: Vec<_> = (0..u).map(|h| rank(t.contraction(a, h as u32))).collect();
    if d.iter().sum::<usize>() + u <= r * (u / 2) {
        return None;
    }
    let mut total = 0;
    let mut cost = vec![0; u * u];
    for x in 1..u {
        for y in 1..x {
            let lb = (d[x] + d[y] + d[x ^ y]).div_ceil(2);
            cost[x * u + y] = lb;
            cost[y * u + x] = lb;
            if x ^ y < y {
                total += lb;
            }
        }
    }
    let peak = (u / 2) * (u / 2 - 1) / 2;
    if total > r * peak {
        return Some(1);
    }
    if u < 8 {
        return None;
    }
    let mut planes = 0;
    for x in 1..u {
        if b.expired() {
            return None;
        }
        for y in x + 1..u {
            if y ^ x < y {
                continue;
            }
            for z in y + 1..u {
                if z ^ x < z || z ^ y < z || z ^ x ^ y < z {
                    continue;
                }
                let sum = cost[x * u + y]
                    + cost[x * u + z]
                    + cost[y * u + z]
                    + cost[(x ^ y) * u + z]
                    + cost[(x ^ z) * u + y]
                    + cost[(y ^ z) * u + x]
                    + cost[(x ^ y) * u + (x ^ z)];
                planes += sum.div_ceil(6);
            }
        }
    }
    let peak = u * (u - 2) * (u - 4) / 192;
    (planes > r * peak).then_some(2)
}
impl Rule for IntegerCuts {
    fn id(&self) -> RuleId {
        RuleId::IntegerCuts
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| possible(s.tensor().dims, a, s.cap())))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let t = s.tensor();
        for a in 0..3 {
            if b.expired() {
                break;
            }
            if possible(t.dims, a, s.cap())
                && let Some(rounds) = rounds(t, a, s.cap(), &b)
            {
                let basis = (0..t.dims[a]).map(|j| 1 << j).collect();
                return Excluded(Step::IntegerCuts(
                    a as u8,
                    Box::new(Witness { rounds, basis }),
                ));
            }
        }
        Open
    }
}
