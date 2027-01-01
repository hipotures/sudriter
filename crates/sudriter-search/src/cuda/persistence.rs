//! Device-only walk state. No history is copied back on the launch path.
use super::{Arc, CudaSlice, CudaStream, Result};
use std::ops::Range;

// Matches device/walk.rs. One lane RNG per thread, then a warp RNG,
// inverse move, and packed adaptation window, padded to a 32-byte sector.
const HISTORY_WORDS: usize = 40;

pub(super) fn allocate(stream: &Arc<CudaStream>, warps: usize) -> Result<CudaSlice<u32>> {
    Ok(stream.alloc_zeros(warps * HISTORY_WORDS)?)
}

pub(super) fn reset(
    stream: &Arc<CudaStream>,
    history: &mut CudaSlice<u32>,
    range: Range<usize>,
) -> Result<()> {
    stream.memset_zeros(
        &mut history.slice_mut(range.start * HISTORY_WORDS..range.end * HISTORY_WORDS),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{Cuda, Population, RECORD, Rng};
    use super::{HISTORY_WORDS, Result};
    use sudriter_core::generate;

    #[test]
    #[ignore = "requires a CUDA device"]
    fn split_launch_preserves_walk_state() -> Result<()> {
        const WARPS: usize = 8;
        // Stop immediately before and at both the adaptive probe boundary
        // (512) and the multi-slot reshuffle boundary (1024).
        const PARTS: [u32; 7] = [173, 338, 1, 307, 204, 1, 37];
        let gpu = Cuda::open(0)?;
        let stream = gpu.ctx.new_stream()?;
        for (m, n, p, width) in [(2, 2, 2, 32), (3, 3, 4, 64), (4, 4, 4, 128)] {
            let t = generate::mm(m, n, p)?;
            let seed = t.terms();
            let make =
                || Population::new(&stream, vec![seed.clone()], &mut Rng::new(0x208751), WARPS);
            let mut once = make()?;
            let mut split = make()?;
            assert_eq!(split.width, width);
            let nonce = 0x352a04;
            once.launch(&stream, &gpu, PARTS.iter().sum(), nonce, 0)?;
            let mut flips = [0u32; WARPS];
            let mut completed = 0;
            for (i, steps) in PARTS.into_iter().enumerate() {
                // Changing the nonce must not reseed a resident warp.
                split.launch(&stream, &gpu, steps, nonce + i as u32, 0)?;
                stream.memcpy_dtoh(&split.state, &mut split.records)?;
                completed += steps;
                let history = stream.clone_dtoh(&split.history)?;
                for (j, h) in history.as_chunks::<HISTORY_WORDS>().0.iter().enumerate() {
                    assert!(h[..33].iter().all(|&x| x != 0));
                    assert_eq!(h[34] & 1023, completed & 1023);
                    assert!((2..=32).contains(&((h[34] >> 10) & 63)));
                    assert!((h[34] >> 16) <= (completed & 511));
                    flips[j] += split.records[j * RECORD + 3];
                }
            }
            stream.memcpy_dtoh(&once.state, &mut once.records)?;
            for (j, &total) in flips.iter().enumerate() {
                let k = j * RECORD;
                assert_eq!(&once.records[k..k + 3], &split.records[k..k + 3]);
                assert_eq!(once.records[k + 3], total);
                assert!(t.verified(&split.read_best(&stream, j)?));
                assert!(t.verified(&split.read(&stream, j, false)?));
            }
            let saved = stream.clone_dtoh(&split.history)?;
            assert_eq!(stream.clone_dtoh(&once.history)?, saved);
            assert_eq!(
                stream.clone_dtoh(&once.current)?,
                stream.clone_dtoh(&split.current)?
            );
            assert_eq!(
                stream.clone_dtoh(&once.best)?,
                stream.clone_dtoh(&split.best)?
            );

            // Replacing an interior cohort clears only the migrated walks.
            split.replace(&stream, 2..6, &mut [seed], &mut Rng::new(89))?;
            let migrated = stream.clone_dtoh(&split.history)?;
            for (j, h) in migrated.as_chunks::<HISTORY_WORDS>().0.iter().enumerate() {
                if (2..6).contains(&j) {
                    assert!(h.iter().all(|&x| x == 0));
                } else {
                    assert_eq!(h, &saved[j * HISTORY_WORDS..(j + 1) * HISTORY_WORDS]);
                }
            }
        }
        Ok(())
    }
}
