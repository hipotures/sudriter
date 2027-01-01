//! Incremental, worker-offloaded orbit propagation for live frontier nodes.
//! Both the configuration and its measurements are local to this run and never
//! serialized into a persistent proof graph.
use serde::Serialize;
use std::sync::Mutex;

use super::FrontierState;

/// Default maximum distance from the root (`root.cap - node.cap`) when
/// `--orbit-propagate` is enabled without an explicit depth bound.
pub const DEFAULT_ORBIT_PROPAGATE_DEPTH: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrbitPropagateConfig {
    /// Maximum distance from root (`root.cap - node.cap`) eligible for
    /// incremental orbit propagation. `None` means all depths.
    pub max_depth: Option<usize>,
}

impl OrbitPropagateConfig {
    pub fn allows_depth(self, depth: usize) -> bool {
        depth != 0 && self.max_depth.is_none_or(|limit| depth <= limit)
    }
}

#[derive(Clone, Copy, Debug, Default, Serialize)]
pub struct OrbitPropagateStats {
    pub depth_limit: Option<u64>,
    pub queued: u64,
    pub completed: u64,
    pub skipped: u64,
    pub worker_s: f64,
    pub blockers: u64,
    pub closed_open: u64,
    pub parent_models: u64,
    pub covers: u64,
    pub cancelled_open: u64,
}

impl FrontierState {
    /// `None` disables incremental orbit propagation (default).
    pub fn set_orbit_propagate(&mut self, config: Option<OrbitPropagateConfig>) {
        self.orbit_propagate = config.map(|cfg| {
            (
                cfg,
                Mutex::new(OrbitPropagateStats {
                    depth_limit: cfg.max_depth.map(|d| d as u64),
                    ..Default::default()
                }),
            )
        });
    }

    pub fn orbit_propagate(&self) -> Option<OrbitPropagateStats> {
        self.orbit_propagate
            .as_ref()
            .map(|(_, stats)| *stats.lock().unwrap())
    }

    pub(super) fn orbit_propagate_config(&self) -> Option<OrbitPropagateConfig> {
        self.orbit_propagate.as_ref().map(|(cfg, _)| *cfg)
    }

    pub(super) fn publish_orbit_propagate(&self, stats: OrbitPropagateStats) {
        if let Some((_, slot)) = &self.orbit_propagate {
            *slot.lock().unwrap() = stats;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disabled_by_default_and_respects_depth_limit() {
        let mut state = FrontierState::default();
        assert!(state.orbit_propagate().is_none());
        assert!(state.orbit_propagate_config().is_none());

        let bounded = OrbitPropagateConfig { max_depth: Some(8) };
        assert!(!bounded.allows_depth(0));
        assert!(bounded.allows_depth(1));
        assert!(bounded.allows_depth(8));
        assert!(!bounded.allows_depth(9));

        state.set_orbit_propagate(Some(bounded));
        assert_eq!(state.orbit_propagate().unwrap().depth_limit, Some(8));

        let unbounded = OrbitPropagateConfig { max_depth: None };
        assert!(!unbounded.allows_depth(0));
        assert!(unbounded.allows_depth(1));
        assert!(unbounded.allows_depth(32));

        state.set_orbit_propagate(Some(unbounded));
        assert_eq!(state.orbit_propagate().unwrap().depth_limit, None);

        state.set_orbit_propagate(None);
        assert!(state.orbit_propagate().is_none());
    }
}
