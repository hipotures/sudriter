use super::*;
pub struct SpanCut;
impl Rule for SpanCut {
    fn id(&self) -> RuleId {
        RuleId::SpanCut
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        let c = s.tensor.dims[2];
        app(e.has(EventMask::ROOT)
            && c <= 18
            && s.cap < s.tensor.bits.len()
            && s.cap >= c
            && s.cap - c <= 5
            && s.tensor.bits.len() <= 128)
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let k = if b.optimized {
            bitops::span(&s.tensor, s.cap)
        } else {
            sudriter_cert::low_span(&s.tensor, s.cap)
        };
        let c = s.tensor.dims[2];
        if let Some(k) = k
            && k + (1usize << (s.cap - c)) <= s.cap
            && bitops::output_rank(&s.tensor) == c
        {
            return Excluded(Step::Span(k as u8));
        }
        Open
    }
}
