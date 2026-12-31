//! Field selection happens before entry into a specialized backend.
pub use sudriter_cert::{FieldSpec, TensorInput};
pub mod f2;
pub mod frontier;
pub use f2::*;
