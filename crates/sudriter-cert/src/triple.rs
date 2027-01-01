//! Ordered collisions for radius 3 after deleting 0 coordinates.
use crate::{TensorF2, radius::Ball};
use anyhow::{Result, ensure};

const BALL: Ball = Ball {
    deleted: 0,
    radius: 3,
};

pub fn eligible(t: &TensorF2, a: usize, r: usize) -> bool {
    BALL.eligible(t, a, r)
}

pub fn excludes(t: &TensorF2, a: usize, r: usize, stop: &dyn Fn() -> bool) -> bool {
    BALL.excludes(t, a, r, stop)
}

pub(crate) fn verify(t: &TensorF2, a: usize, r: usize) -> Result<()> {
    ensure!(
        excludes(t, a, r, &|| false),
        "no triple collision contradiction"
    );
    Ok(())
}
