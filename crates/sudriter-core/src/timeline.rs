//! Optional per-worker event summaries. Record starts even for slow calls.
//! Bursts are coalesced in 100 ms bins and flushed once per publication.
use super::N;
use std::{sync::Mutex, time::Instant};

const WINDOW_NS: u64 = 100_000_000;
const LIMIT: usize = 64;

#[derive(Clone, Copy, Debug)]
pub struct Mark {
    pub rule: usize,
    pub cut: bool,
    pub first_ns: u64,
    pub last_ns: u64,
    pub count: u64,
}

impl Mark {
    fn push(self, list: &mut Vec<Self>) {
        let saturated = list.len() >= LIMIT;
        if let Some(last) = list.last_mut()
            && (saturated || last.first_ns / WINDOW_NS == self.first_ns / WINDOW_NS)
        {
            last.first_ns = last.first_ns.min(self.first_ns);
            last.last_ns = last.last_ns.max(self.last_ns);
            last.count += self.count;
        } else {
            list.push(self);
        }
    }
}

type Slots = [Vec<Mark>; N * 2];
pub struct RuleTimeline {
    epoch: Instant,
    workers: Vec<Mutex<Slots>>,
}

impl RuleTimeline {
    pub fn new(epoch: Instant, workers: usize) -> Self {
        Self {
            epoch,
            workers: (0..workers.max(1))
                .map(|_| Mutex::new(std::array::from_fn(|_| Vec::new())))
                .collect(),
        }
    }

    pub(crate) fn record(&self, rule: usize, cut: bool, at: Instant) {
        let worker = rayon::current_thread_index().unwrap_or(0) % self.workers.len();
        let ns = at.saturating_duration_since(self.epoch).as_nanos() as u64;
        let mut slots = self.workers[worker].lock().unwrap();
        Mark {
            rule,
            cut,
            first_ns: ns,
            last_ns: ns,
            count: 1,
        }
        .push(&mut slots[2 * rule + usize::from(cut)]);
    }

    pub fn drain(&self) -> Vec<Mark> {
        let mut events = Vec::new();
        for shard in &self.workers {
            for group in shard.lock().unwrap().iter_mut() {
                events.append(group);
            }
        }
        events.sort_unstable_by_key(|e| e.first_ns);
        let mut merged: Slots = std::array::from_fn(|_| Vec::new());
        for item in events.drain(..) {
            item.push(&mut merged[2 * item.rule + usize::from(item.cut)]);
        }
        events.extend(merged.into_iter().flatten());
        events.sort_unstable_by_key(|e| e.first_ns);
        events
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bursts_keep_counts_and_do_not_repeat_on_heartbeat() {
        let start = Instant::now();
        let trace = RuleTimeline::new(start, 2);
        for i in 0..1000 {
            trace.record(0, false, start + std::time::Duration::from_millis(i * 10));
        }
        trace.record(0, true, start);
        let events = trace.drain();
        assert_eq!(events.len(), LIMIT + 1);
        assert_eq!(
            events
                .iter()
                .filter(|e| !e.cut)
                .map(|e| e.count)
                .sum::<u64>(),
            1000
        );
        assert_eq!(events.last().unwrap().last_ns, 9_990_000_000);
        assert!(trace.drain().is_empty());
    }
}
