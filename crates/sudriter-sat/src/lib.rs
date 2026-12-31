//! Optional leaf adapter. No unchecked negative reply has a path to a proof.
use sudriter_cert::{TensorF2, Term};
pub trait LeafBackend: Send + Sync {
    fn candidate(&self, t: &TensorF2, cap: usize) -> Option<Vec<Term>>;
}
pub struct Disabled;
impl LeafBackend for Disabled {
    fn candidate(&self, _: &TensorF2, _: usize) -> Option<Vec<Term>> {
        None
    }
}
