use super::*;
pub struct RestrictedRQ;

impl RestrictedRQ {
    pub fn shape_filter(dims: [usize; 3], cap: usize) -> Option<&'static str> {
        let [a, b, _] = dims;
        if !sudriter_cert::valid_class_shape(dims) {
            Some("RestrictedRQ requires parent class storage a+b ≤ 16 and ab ≤ 64")
        } else if cap >= a * b {
            Some("Target already meets the coordinate upper bound ab")
        } else {
            quotient::Quotient::shape_filter(dims, cap)
        }
    }
}

impl Rule for RestrictedRQ {
    fn id(&self) -> RuleId {
        RuleId::RestrictedRQ
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && Self::shape_filter(s.tensor.dims, s.cap).is_none())
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        app(self.probe(s, e) == Applicability::Run
            && quotient::scan_limits(s, b, self.id())
                .iter()
                .any(Option::is_some))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        if !fits(s) {
            return Open;
        }
        let mut bans = vec![];
        for (a, limit) in quotient::scan_limits(s, &b, self.id())
            .into_iter()
            .enumerate()
        {
            let Some(limit) = limit else { continue };
            let n = s.tensor.dims[a];
            let child = b.limited(limit);
            for x in 1..1 << n {
                if b.expired() {
                    return Open;
                }
                let mut q = NodeState::new(s.tensor.quotient(a, x), s.cap - 1);
                if let Excluded(p) = leaf(&mut q, &child) {
                    bans.push((a as u8, x, p));
                    if x <= 64 {
                        b.stats.masks[b.axes[a]].fetch_or(1 << (x - 1), Relaxed);
                    }
                }
            }
        }
        if bans.is_empty() {
            return Open;
        }
        // Restricted products need only extend to min(cap, dim span(allowed)).
        labels_2a::decide(s, &b, &bans, RuleId::RestrictedRQ)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sudriter_cert::{encode, verify_bytes};

    #[test]
    fn packed_parent_retains_directions_above_the_telemetry_mask() {
        for n in [10, 11] {
            let mut t = TensorF2::zero([n, 2, 2]);
            let top = 1 << (n - 1);
            t.add([1, 1, 2]);
            t.add([1, 2, 1]);
            t.add([top, 1, 1]);
            let mut s = NodeState::new(t.clone(), 2);
            let mut b = Budget::new(8192, Duration::from_secs(10));
            let Excluded(p) = dispatch(&RestrictedRQ, &mut s, EventMask::ROOT, &b) else {
                panic!("expected a restricted class proof");
            };
            assert!(
                matches!(&p, Step::Restricted(xs, _) if xs.iter().any(|&(a, x, _)| a == 0 && x == top))
            );
            let (bytes, _) = encode(&t, 2, &p).unwrap();
            verify_bytes(&t, 2, &bytes).unwrap();
            b.frontier = true;
            assert_eq!(
                RestrictedRQ.probe_with_budget(&s, EventMask::ROOT, &b),
                Applicability::Skip
            );
        }
    }

    #[test]
    fn never_pack_an_oversized_parent_or_scan_an_impossible_leaf() {
        assert!(RestrictedRQ::shape_filter([10, 10, 16], 16).is_some());
        assert!(RestrictedRQ::shape_filter([10, 6, 16], 31).is_some());
        assert!(RestrictedRQ::shape_filter([10, 6, 16], 16).is_none());
    }
}
