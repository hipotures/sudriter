//! An exact fiber is an affine space of kernel slices. For a fixed tensor,
//! direction and number of slots, its linear part is the span of the
//! unaffected outer products. A change of basis or term order is immaterial.
use super::{TensorF2, Term, ones};
use sha2::{Digest, Sha256};

/// Stable identifier within one target. Only for counting completed fibers.
pub fn fiber_id(t: &TensorF2, axis: usize, x: u32, w: &[Term]) -> [u8; 32] {
    let a = (axis + 1) % 3;
    let b = (axis + 2) % 3;
    let mut basis: Vec<(usize, [u32; 32])> = Vec::new();
    for term in w {
        let mut row = [0; 32];
        for i in ones(term[a]) {
            row[i] = term[b];
        }
        for (p, v) in &basis {
            if row[p / 32] >> (p % 32) & 1 != 0 {
                for (r, &y) in row.iter_mut().zip(v) {
                    *r ^= y;
                }
            }
        }
        let Some(i) = row.iter().position(|&y| y != 0) else {
            continue;
        };
        let p = 32 * i + row[i].trailing_zeros() as usize;
        for (_, v) in &mut basis {
            if v[i] >> (p % 32) & 1 != 0 {
                for (r, &y) in v.iter_mut().zip(&row) {
                    *r ^= y;
                }
            }
        }
        basis.insert(basis.partition_point(|&(q, _)| q < p), (p, row));
    }
    let mut digest = Sha256::new();
    digest.update([axis as u8, t.dims[a] as u8, t.dims[b] as u8]);
    digest.update(x.to_le_bytes());
    digest.update((w.len() as u64).to_le_bytes());
    for (_, v) in basis {
        for y in &v[..t.dims[a]] {
            digest.update(y.to_le_bytes());
        }
    }
    digest.finalize().into()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_affine_space_counts_once_even_after_a_flip() {
        let t = TensorF2::zero([3, 3, 3]);
        let id = |w: &[Term]| fiber_id(&t, 0, 1, w);
        let f = id(&[[1, 1, 1], [2, 1, 2]]);
        assert_eq!(f, id(&[[2, 1, 3], [3, 1, 1]]));
        assert_ne!(f, id(&[[2, 1, 3], [3, 2, 1]]));
    }
}
