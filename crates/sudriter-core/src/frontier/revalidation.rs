//! Periodic model propagation is local to this run. Neither the timer nor
//! its measurements belong in a persistent proof graph.
use super::{FrontierState, Metrics};
use serde::Serialize;
use std::{
    sync::Mutex,
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Default, Serialize)]
pub struct RevalidationStats {
    pub interval_s: u64,
    pub stage: &'static str,
    pub passes: u64,
    pub total_s: f64,
    pub drain_s: f64,
    pub last_s: f64,
    pub live_before: u64,
    pub live_after: u64,
    pub models: u64,
    pub covers: u64,
}

impl FrontierState {
    /// Zero disables periodic passes. Restore always performs its own check.
    pub fn set_revalidate_secs(&mut self, secs: u64) {
        self.revalidation = (secs != 0).then(|| {
            Mutex::new(RevalidationStats {
                interval_s: secs,
                stage: "Waiting",
                ..Default::default()
            })
        });
    }

    pub fn revalidation(&self) -> Option<RevalidationStats> {
        self.revalidation.as_ref().map(|s| *s.lock().unwrap())
    }

    pub(super) fn revalidation_timer(&self) -> Option<Timer<'_>> {
        let stats = self.revalidation.as_ref()?;
        Some(Timer {
            stats,
            interval: Duration::from_secs(stats.lock().unwrap().interval_s),
            last_end: Instant::now(),
            draining: None,
        })
    }
}

pub(super) struct Timer<'a> {
    stats: &'a Mutex<RevalidationStats>,
    interval: Duration,
    last_end: Instant,
    draining: Option<Instant>,
}

impl Timer<'_> {
    /// Once due, keep admissions closed until the coordinator has received
    /// every outstanding result. Never queue missed ticks during a long pass.
    pub(super) fn due(&mut self) -> bool {
        if self.draining.is_some() {
            return true;
        }
        let now = Instant::now();
        if now.duration_since(self.last_end) < self.interval {
            return false;
        }
        self.draining = Some(now);
        true
    }

    pub(super) fn begin(&self, before: &Metrics) {
        let mut stats = self.stats.lock().unwrap();
        stats.stage = "Running";
        stats.drain_s = self.draining.unwrap().elapsed().as_secs_f64();
        stats.live_before = before.live_open;
        stats.live_after = before.live_open;
        stats.last_s = 0.0;
        stats.models = 0;
        stats.covers = 0;
    }

    pub(super) fn finish(&mut self, before: &Metrics, after: &Metrics, complete: bool) {
        self.last_end = Instant::now();
        let elapsed = self.last_end.duration_since(self.draining.take().unwrap());
        let mut stats = self.stats.lock().unwrap();
        stats.stage = if complete { "Complete" } else { "Interrupted" };
        stats.passes += u64::from(complete);
        stats.last_s = elapsed.as_secs_f64();
        stats.total_s += stats.last_s;
        stats.live_after = after.live_open;
        stats.models = after.witnesses.saturating_sub(before.witnesses);
        stats.covers = after
            .invalidated_covers
            .saturating_sub(before.invalidated_covers);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disabled_by_default_and_rearmed_from_completion() {
        let mut state = FrontierState::default();
        assert!(state.revalidation_timer().is_none());
        state.set_revalidate_secs(10);
        let mut timer = state.revalidation_timer().unwrap();
        assert!(!timer.due());
        timer.last_end -= Duration::from_secs(10);
        assert!(timer.due());
        let start = timer.draining.unwrap();
        assert!(timer.due());
        assert_eq!(timer.draining, Some(start));
        let before = Metrics {
            live_open: 8,
            witnesses: 1,
            invalidated_covers: 10,
            ..Default::default()
        };
        timer.begin(&before);
        assert_eq!(state.revalidation().unwrap().stage, "Running");
        timer.draining = Some(start - Duration::from_secs(25));
        let mut after = before;
        after.live_open -= 5;
        after.witnesses += 2;
        after.invalidated_covers += 3;
        timer.finish(&before, &after, true);
        assert!(!timer.due());
        let stats = state.revalidation().unwrap();
        assert_eq!((stats.passes, stats.models, stats.covers), (1, 2, 3));
        assert_eq!((stats.live_before, stats.live_after), (8, 3));
        assert!(stats.total_s >= 25.0);
        assert_eq!(stats.total_s, stats.last_s);

        timer.last_end -= Duration::from_secs(10);
        assert!(timer.due());
        timer.begin(&after);
        timer.finish(&after, &after, false);
        let interrupted = state.revalidation().unwrap();
        assert_eq!(interrupted.stage, "Interrupted");
        assert_eq!(interrupted.passes, 1);
        assert_eq!((interrupted.models, interrupted.covers), (0, 0));
        assert!(interrupted.total_s >= stats.total_s);
        state.set_revalidate_secs(0);
        assert!(state.revalidation().is_none());
    }
}
