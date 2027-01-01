//! Replay the binary distance-four packing bound from the tensor and axis alone.
use crate::{TensorF2, insert, ones, rank};
use anyhow::{Context, Result, ensure};

/// Each rank-four contraction contributes exactly 15 × 15 packed u64 keys.
/// Bound the sort buffer to 1,843,200 bytes per concurrent check.
pub const MAX_PAIR_PACKING_MASKS: usize = 1024;
const PAIRS_PER_MASK: usize = 15 * 15;

// Extend the span by the disjoint translate of all vectors already present.
fn span_four(rows: &[u32]) -> Result<[u32; 16]> {
    let mut pivots = [0; 32];
    let mut span = [0; 16];
    let mut len = 1;
    for &v in rows {
        if insert(&mut pivots, v) {
            ensure!(len < span.len(), "pair packing support rank");
            for i in 0..len {
                span[len + i] = span[i] ^ v;
            }
            len *= 2;
        }
    }
    ensure!(len == span.len(), "pair packing support rank");
    Ok(span)
}

/// Pad a putative decomposition to r terms by zeros. Its n-dimensional
/// binary activation code has distance at least four, since the rank of
/// each nonzero contraction is at most the weight of the corresponding word.
/// Of Q cosets, r+1 are already occupied by zero and the single errors.
/// Pair errors use only the remaining cosets. A coset with m pairs gives
/// at least m-1 collisions. Two colliding pairs must be disjoint, and their
/// union is a weight-four codeword with just three partitions into pairs.
/// Thus P+r+1 ≤ Q+3 A₄, where A₄ counts weight-four codewords.
///
/// Each such codeword activates exactly four nonzero terms. Its contraction
/// has rank four, so the two surviving sets of factors span precisely the
/// column and row spaces. Each term therefore participates in at most J
/// weight-four words, where J is the largest joint support count over all
/// rank-four contractions. Counting incidences gives 4 A₄ ≤ r J.
pub(super) fn verify(t: &TensorF2, axis: usize, r: usize) -> Result<()> {
    let n = t.dims[axis];
    ensure!(
        (1..=16).contains(&n) && (n..=31).contains(&r),
        "pair packing shape"
    );
    let q = 1u64 << (r - n);
    let r = r as u64;
    let pairs = r * (r - 1) / 2;
    let lhs = 4 * (pairs + r + 1);
    ensure!(lhs > 4 * q, "pair packing space");

    let mut votes = Vec::new();
    let masks = (1u32 << n) - 1;
    for h in 1..=masks {
        let rows = t.contraction(axis, h);
        let k = rank(rows.iter().copied());
        ensure!(k >= 4, "pair packing distance");
        if k != 4 {
            continue;
        }
        ensure!(
            votes.len() < MAX_PAIR_PACKING_MASKS * PAIRS_PER_MASK,
            "pair packing mask limit"
        );
        if votes.is_empty() {
            votes
                .try_reserve_exact(MAX_PAIR_PACKING_MASKS.min(masks as usize) * PAIRS_PER_MASK)
                .context("pair packing vote allocation")?;
        }
        let mut cols = [0u32; 32];
        for (i, &row) in rows.iter().enumerate() {
            for j in ones(row) {
                cols[j] |= 1u32 << i;
            }
        }
        let xs = span_four(&cols)?;
        let ys = span_four(&rows)?;
        for &x in &xs[1..] {
            for &y in &ys[1..] {
                votes.push((u64::from(x) << 32) | u64::from(y));
            }
        }
    }
    votes.sort_unstable();
    let j = votes
        .chunk_by(|x, y| x == y)
        .map(|g| g.len())
        .max()
        .unwrap_or(0) as u64;
    ensure!(lhs > 4 * q + 3 * r * j, "pair packing inequality");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Step, encode, verify_bytes};

    fn replay(t: &TensorF2, r: usize, axis: u8) -> Result<()> {
        let proof = Step::PairPacking(axis);
        let (bytes, _) = encode(t, r, &proof)?;
        let (checked, _) = verify_bytes(t, r, &bytes)?;
        assert_eq!(checked, proof);
        assert_eq!(checked.name(), "Packing");
        Ok(())
    }

    #[test]
    fn counts_joint_support_on_each_axis() -> Result<()> {
        // [I; 0], [0; I] and [I; I] have the same row space. Their column
        // spaces intersect only at zero, so J=1. The transpose exchanges
        // the roles. At r=6 we require 88 > 64 + 18 J.
        let mut t = TensorF2::zero([2, 8, 4]);
        for i in 0..4 {
            t.add([1, 1 << i, 1 << i]);
            t.add([2, 1 << (i + 4), 1 << i]);
        }
        for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [2, 1, 0]] {
            let axis = order.iter().position(|&i| i == 0).unwrap();
            replay(&t.permute(order), 6, axis as u8)?;
        }
        // Three invertible matrices of size four give J=3.
        let shared = TensorF2 {
            dims: [2, 4, 4],
            bits: vec![1, 2, 4, 8, 2, 3, 8, 12],
        };
        assert_eq!(
            replay(&shared, 6, 0).unwrap_err().to_string(),
            "pair packing inequality"
        );
        Ok(())
    }

    #[test]
    fn rejects_equality_and_dependent_masks_on_actual_models() -> Result<()> {
        let mut t = TensorF2::zero([4, 4, 1]);
        let terms: Vec<_> = (0..4).map(|i| [1 << i, 1 << i, 1]).collect();
        for &v in &terms {
            t.add(v);
        }
        assert!(t.verified(&terms));
        replay(&t, 3, 2)?;
        // At the exact rank the inequality becomes 44 > 32 + 12.
        assert_eq!(
            replay(&t, 4, 2).unwrap_err().to_string(),
            "pair packing inequality"
        );

        let mut repeated = TensorF2::zero([2, 4, 4]);
        let terms: Vec<_> = (0..4).map(|i| [3, 1 << i, 1 << i]).collect();
        for &v in &terms {
            repeated.add(v);
        }
        assert!(repeated.verified(&terms));
        // The two unit masks have rank four but their sum contracts to zero.
        assert_eq!(
            replay(&repeated, 4, 0).unwrap_err().to_string(),
            "pair packing distance"
        );
        Ok(())
    }

    #[test]
    fn no_rank_four_contraction_means_zero_votes() -> Result<()> {
        let mut t = TensorF2::zero([5, 5, 1]);
        for i in 0..5 {
            t.add([1 << i, 1 << i, 1]);
        }
        replay(&t, 4, 2)?;
        assert_eq!(
            replay(&t, 5, 2).unwrap_err().to_string(),
            "pair packing space"
        );
        Ok(())
    }

    #[test]
    fn rejects_invalid_shape_and_mask_overflow() {
        let t = TensorF2::zero([17, 4, 4]);
        for (r, a) in [(17, 0), (3, 1), (32, 1)] {
            assert_eq!(
                replay(&t, r, a).unwrap_err().to_string(),
                "pair packing shape"
            );
        }
        assert_eq!(replay(&t, 4, 3).unwrap_err().to_string(), "axis");

        // Every nonzero h yields h, Xh, X²h, X³h as four independent rows
        // of binary polynomial coefficients. There are 2^11-1 such masks.
        let mut t = TensorF2::zero([11, 4, 14]);
        for i in 0..11 {
            for j in 0..4 {
                t.bits[4 * i + j] = 1 << (i + j);
            }
        }
        assert_eq!(
            replay(&t, 11, 0).unwrap_err().to_string(),
            "pair packing mask limit"
        );
    }
}
