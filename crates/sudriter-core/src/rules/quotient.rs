use super::*;
pub struct Quotient;

// SDT encodes at most 1,024 children of a mandatory hyperplane cover.
const COVER_WIDTHS: std::ops::RangeInclusive<usize> = 2..=11;

// Necessary conditions for at least one negative leaf. Concision may shrink
// the output, so use the largest possible full output rank for each bound.
// A contraction cannot beat the flattening bounds on its two remaining modes.
fn eligible(mut dims: [usize; 3], cap: usize, axis: usize) -> bool {
    if cap == 0 || !COVER_WIDTHS.contains(&dims[axis]) {
        return false;
    }
    dims[axis] -= 1;
    let [a, b, c] = dims;
    let r = cap - 1;
    if r >= a * b {
        return false;
    }
    if r < a.max(b).max(c) {
        return true;
    }
    // Reducing the output rank by one decreases the minimum low-rank
    // span by at most one, while 2^(r-c) increases by at least one.
    (sudriter_cert::valid_class_shape(dims) && r - c <= 5)
        || span_cut::SpanCut::shape_filter([a, b, c.min(18)], r).is_none()
}

impl Quotient {
    pub fn shape_filter(dims: [usize; 3], cap: usize) -> Option<&'static str> {
        if cap == 0 {
            Some("Quotient requires a positive target")
        } else if !dims[..2].iter().any(|n| COVER_WIDTHS.contains(n)) {
            Some("No input axis has SDT cover width 2…11")
        } else if !(0..2).any(|axis| eligible(dims, cap, axis)) {
            Some("No quotient can close by flattening, SpanCut or packed class bounds")
        } else {
            None
        }
    }
}

// Keep the existing small scans. Wider scans share a single node allowance
// across both axes at the root. The frontier already schedules individual
// directions and revisits RQ on proven bans, so avoid repeating large scans.
pub(super) fn scan_limits(s: &NodeState, b: &Budget, rule: RuleId) -> [Option<usize>; 2] {
    let restricted = rule == RuleId::RestrictedRQ;
    let dims = s.tensor.dims;
    let wide = dims[0].max(dims[1]) > 9;
    let counts: [usize; 2] = std::array::from_fn(|axis| {
        let n = dims[axis];
        if !eligible(dims, s.cap, axis) || (b.frontier && wide && (restricted || n > 9)) {
            0
        } else if restricted {
            (1 << n) - 1
        } else {
            1 << (n - 1)
        }
    });
    let limit = if restricted { 4096 } else { 8192 };
    if wide && !b.frontier {
        let share = b.nodes / (counts[0] + counts[1]).max(1);
        counts.map(|count| (count > 0 && share > 0).then_some(share.min(limit)))
    } else {
        counts.map(|count| (count > 0).then_some(limit))
    }
}

impl Rule for Quotient {
    fn id(&self) -> RuleId {
        RuleId::Quotient
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && Self::shape_filter(s.tensor.dims, s.cap).is_none())
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        app(self.probe(s, e) == Applicability::Run
            && scan_limits(s, b, self.id()).iter().any(Option::is_some))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for (a, limit) in scan_limits(s, &b, self.id()).into_iter().enumerate() {
            let Some(limit) = limit else { continue };
            let n = s.tensor.dims[a];
            let Some(h) = (0..n)
                .rev()
                .map(|i| 1u32 << i)
                .find(|&h| s.tensor.contraction(a, h).iter().any(|&v| v != 0))
            else {
                continue;
            };
            let child = b.limited(limit);
            let mut proofs = vec![];
            for x in directions(n, h) {
                if b.expired() {
                    return Open;
                }
                let mut q = NodeState::new(s.tensor.quotient(a, x), s.cap - 1);
                let Excluded(p) = leaf(&mut q, &child) else {
                    break;
                };
                proofs.push(p);
            }
            if proofs.len() == 1 << (n - 1) {
                return Excluded(Step::Cover(a as u8, h, proofs));
            }
        }
        Open
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sudriter_cert::{encode, verify_bytes};

    #[test]
    fn complete_wide_covers_replay_in_sdt_order() {
        for n in [10, 11] {
            let mut t = TensorF2::zero([n, 10, 16]);
            // The only slice using the top row also has an independent
            // marker column. No slice combination using it has rank one.
            let top = 1 << (n - 1);
            t.add([top, 1 << 9, 1]);
            t.add([1, 1 << 8, 1]);
            for i in 0..15 {
                t.add([1 << (i / 8), 1 << (i % 8), 2 << i]);
            }
            let mut s = NodeState::new(t.clone(), 16);
            let b = Budget::new(8192, Duration::from_secs(10));
            let Excluded(p) = dispatch(&Quotient, &mut s, EventMask::ROOT, &b) else {
                panic!("expected a full cover");
            };
            assert!(matches!(&p, Step::Cover(0, h, v) if *h == top && v.len() == 1 << (n - 1)));
            let (bytes, _) = encode(&t, 16, &p).unwrap();
            verify_bytes(&t, 16, &bytes).unwrap();
        }
    }

    #[test]
    fn skip_ineffective_or_unfunded_scans_and_never_close_partial_covers() {
        let mut t = TensorF2::zero([10, 10, 16]);
        for i in 0..9 {
            t.add([1 << i; 3]);
        }
        // The first direction closes and the second kills one planted term.
        t.add([513, 513, 512]);
        let mut s = NodeState::new(t.clone(), 31);
        assert_eq!(Quotient.probe(&s, EventMask::ROOT), Applicability::Skip);
        s.reset(t, 10);
        let mut b = Budget::new(1024, Duration::from_secs(10));
        assert_eq!(
            Quotient.probe_with_budget(&s, EventMask::ROOT, &b.limited(1023)),
            Applicability::Skip
        );
        assert_eq!(
            Quotient.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Run
        );
        assert!(matches!(
            dispatch(&Quotient, &mut s, EventMask::ROOT, &b),
            Open
        ));
        assert!(b.stats.wins[RuleId::Concision as usize].load(Relaxed) > 0);
        b.frontier = true;
        assert_eq!(
            Quotient.probe_with_budget(&s, EventMask::ROOT, &b),
            Applicability::Skip
        );
    }
}
