use super::*;
pub struct SpanCut;
impl SpanCut {
    // Keep both slice dimensions as large as possible subject to the
    // checker's packed matrix limit. A projection never spends a term.
    fn packed_shape([a, b, c]: [usize; 3]) -> [usize; 3] {
        if a * b <= 128 {
            [a, b, c]
        } else if a >= b {
            [128 / b, b, c]
        } else {
            [a, 128 / a, c]
        }
    }

    pub fn shape_filter(dims: [usize; 3], cap: usize) -> Option<&'static str> {
        let [a, b, c] = Self::packed_shape(dims);
        if c > 18 {
            return Some("Span verification needs c ≤ 18");
        }
        if cap < c || cap >= a * b {
            return Some("Needs c ≤ target < projected matrix area");
        }
        // On a concise output the kernel of deleting two rows consists
        // entirely of rank-at-most-two slices. Count the corresponding
        // kernel for columns as well and use the larger lower bound on k.
        let k_min = c.saturating_sub((a.saturating_sub(2) * b).min(b.saturating_sub(2) * a));
        if cap - c > 5 || k_min + (1usize << (cap - c)) > cap {
            return Some("Even the minimum low-rank span violates k + 2^(target − c) ≤ target");
        }
        None
    }
}
impl Rule for SpanCut {
    fn id(&self) -> RuleId {
        RuleId::SpanCut
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && Self::shape_filter(s.tensor.dims, s.cap).is_none())
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        app(self.probe(s, e) == Applicability::Run
            && (s.tensor.bits.len() <= 128 || b.nodes >= 1usize << s.tensor.dims[2]))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let dims = Self::packed_shape(s.tensor.dims);
        let projection = dims
            .iter()
            .zip(s.tensor.dims)
            .position(|(&x, y)| x < y)
            .map(|axis| {
                let map: Vec<_> = (0..dims[axis]).map(|i| 1u32 << i).collect();
                let t = s.tensor.map(axis, &map);
                (axis, map, t)
            });
        let t = projection.as_ref().map_or(&s.tensor, |(_, _, t)| t);
        let c = dims[2];
        if bitops::output_rank(t) != c {
            return Open;
        }
        let k = if b.optimized {
            bitops::span(t, s.cap)
        } else {
            sudriter_cert::low_span(t, s.cap)
        };
        if let Some(k) = k
            && k + (1usize << (s.cap - c)) <= s.cap
        {
            let step = Step::Span(k as u8);
            return Excluded(match projection {
                Some((axis, map, _)) => Step::Project(axis as u8, map, Box::new(step)),
                None => step,
            });
        }
        Open
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn impossible_span_inequalities_skip_enumeration() {
        assert!(SpanCut::shape_filter([10, 10, 16], 31).is_some());
        assert!(SpanCut::shape_filter([9, 10, 15], 20).is_some());
        assert!(SpanCut::shape_filter([2, 8, 7], 7).is_some());
        assert!(SpanCut::shape_filter([9, 10, 15], 19).is_none());
    }

    #[test]
    fn packed_projection_replays_with_the_original_cap() {
        // Three disjoint copies of a 3×4 matrix give minimum rank three.
        // The extra rows keep both input axes concise before projection.
        let mut t = TensorF2::zero([12, 12, 12]);
        for i in 0..12 {
            for block in 0..3 {
                t.add([1 << (i / 4 + 3 * block), 1 << (i % 4 + 4 * block), 1 << i]);
            }
        }
        for i in 0..3 {
            t.add([1 << (i + 9), 1 << (i + 1), 1 << i]);
        }
        assert_eq!(t.ranks(), t.dims);
        let mut s = NodeState::new(t, 12);
        let b = Budget::new(1 << 12, std::time::Duration::from_secs(5));
        assert_eq!(
            SpanCut.probe_with_budget(&s, EventMask::ROOT, &b.limited(100)),
            Applicability::Skip
        );
        let Excluded(p) = dispatch(&SpanCut, &mut s, EventMask::ROOT, &b) else {
            panic!("expected a projected span cut");
        };
        assert!(matches!(&p, Step::Project(0, _, _)));
        let (bytes, _) = sudriter_cert::encode(&s.tensor, s.cap, &p).unwrap();
        sudriter_cert::verify_bytes(&s.tensor, s.cap, &bytes).unwrap();
    }
}
