//! Exercise the real CUDA driver from raw inputs, without proof workers,
//! an analysis map, a saved witness or a checkpoint.
#![cfg(feature = "cuda")]

use std::time::Duration;
use sudriter_core::{Budget, generate};
use sudriter_search::{Activity, ConstructiveBackend, Request, check_entries, cuda::Cuda};

#[test]
#[ignore = "requires a CUDA device"]
fn verified_blocks_reach_the_driver_and_the_incumbent() -> anyhow::Result<()> {
    let gpu = Cuda::open(0)?;
    let raw = generate::mm(2, 3, 7)?;
    let dense = generate::dense(raw.clone(), 42)?.0.permute([2, 0, 1]);
    for t in [raw, dense] {
        let activity = Activity::with_walk_salt(42);
        let w = gpu
            .search(Request {
                input: &t,
                target: 35,
                seed: None,
                workers: 1,
                budget: Budget::new(1024, Duration::from_secs(2)),
                plateau: Duration::ZERO,
                activity: &activity,
            })?
            .unwrap();
        assert_eq!(w.len(), 35);
        assert!(check_entries(&t, &w));
        assert_eq!(activity.best_model(), Some(w));
    }
    Ok(())
}
