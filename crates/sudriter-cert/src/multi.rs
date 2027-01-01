//! Ordered collisions for radius 2 after deleting 2 coordinates.
use crate::{TensorF2, radius::Ball};
use anyhow::{Result, ensure};

const BALL: Ball = Ball {
    deleted: 2,
    radius: 2,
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
        "no multi collision contradiction"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Step, verify};

    #[test]
    fn rejects_zero_distance_invalid_caps_and_cancellation() {
        let t = TensorF2::zero([6, 6, 2]);
        assert!(!excludes(&t, 2, 6, &|| true));
        assert!(verify(&t, 6, &Step::MultiPuncture(2)).is_err());
        assert!(!eligible(&t, 3, 6));
        assert!(!eligible(&t, 2, usize::MAX));
        assert!(!eligible(&t, 2, 31));
        assert!(!eligible(&t, 2, 4));
    }
}
