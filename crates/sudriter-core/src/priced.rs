//! Share at most one node's data between consecutive pricing probes.
//! Cache keys include every tensor entry. No search data goes to replay.
use super::{Budget, EventMask, NodeState, RuleOutcome, Step, TensorF2, scan};
use std::cell::RefCell;
use sudriter_cert::coding::pricing::{Profile, eligible};

struct Last {
    tensor: TensorF2,
    cap: usize,
    axes: [Option<Option<Profile>>; 3],
}
thread_local! {
    static CACHE: RefCell<Option<Last>> = const { RefCell::new(None) };
}

pub(in crate::f2) fn possible(s: &NodeState, events: EventMask) -> bool {
    events.has(EventMask::ROOT) && (0..3).any(|axis| eligible(s.tensor(), axis, s.cap()))
}

pub(in crate::f2) fn search(
    s: &NodeState,
    b: &Budget,
    price: fn(&Profile, &dyn Fn() -> bool) -> Option<u8>,
    leaf: fn(u8, u8) -> Step,
) -> RuleOutcome {
    let t = s.tensor();
    let r = s.cap();
    CACHE.with_borrow_mut(|entry| {
        if entry
            .as_ref()
            .is_none_or(|old| old.cap != r || old.tensor != *t)
        {
            *entry = Some(Last {
                tensor: t.clone(),
                cap: r,
                axes: Default::default(),
            });
        }
        let cache = entry.as_mut().unwrap();
        for axis in 0..3 {
            if b.expired() {
                break;
            }
            if !eligible(t, axis, r) {
                continue;
            }
            if cache.axes[axis].is_none() {
                let c = scan(t, axis, 2, b);
                if b.expired() {
                    break;
                }
                cache.axes[axis] = Some(c.and_then(|c| Profile::from_census(t, axis, r, c)));
            }
            if let Some(Some(profile)) = &cache.axes[axis]
                && let Some(n) = price(profile, &|| b.expired())
            {
                let proof = leaf(axis as u8, n);
                debug_assert!(sudriter_cert::verify(t, r, &proof).is_ok());
                return RuleOutcome::Excluded(proof);
            }
        }
        RuleOutcome::Open
    })
}
