//! Host-only global changes of product basis for isolated or stalled anchors.
use super::{ELITES, MAX_WIDTH, check_entries};
use sudriter_core::{TensorF2, Term, ones, rank};

fn isolated(terms: &[Term]) -> bool {
    terms
        .iter()
        .enumerate()
        .all(|(i, v)| terms[..i].iter().all(|w| (0..3).all(|d| v[d] != w[d])))
}

pub(super) fn leading_family(starts: &[Vec<Term>]) -> usize {
    if starts.len() < 2 || starts[0].len() != starts[1].len() {
        return 1;
    }
    starts
        .iter()
        .take_while(|v| v.len() == starts[0].len() && isolated(v))
        .count()
        .max(1)
}

// If P* = XOR_j P_j = x y^t then replacing P_i by P* and adding its
// coefficient to every other coefficient preserves the whole tensor.
fn exchanges(terms: &[Term], stagnant: bool, mut offer: impl FnMut(Vec<Term>)) {
    if terms.len() < 3 {
        return;
    }
    for d in 0..3 {
        let (e, f) = ((d + 1) % 3, (d + 2) % 3);
        // Reject dense misses with two projected rows before expanding
        // every set bit. A rank-one matrix stays rank at most one under
        // any row projection, including folding the high half onto the low.
        if terms.len() > 32 {
            let (mut a, mut b) = (0, 0);
            for v in terms {
                let x = v[e] ^ (v[e] >> 16);
                a ^= (x & 1).wrapping_neg() & v[f];
                b ^= ((x >> 1) & 1).wrapping_neg() & v[f];
            }
            if a != 0 && b != 0 && a != b {
                continue;
            }
        }
        let mut rows = [0u32; 32];
        for v in terms {
            for i in ones(v[e]) {
                rows[i] ^= v[f];
            }
        }
        let Some(y) = rows.iter().copied().find(|&r| r != 0) else {
            continue;
        };
        if rows.iter().any(|&r| r != 0 && r != y) {
            continue;
        }
        // Pay for the isolation test only after a rank-one hit.
        if !stagnant && !isolated(terms) {
            return;
        }
        let x = rows
            .iter()
            .enumerate()
            .fold(0, |mask, (i, &r)| mask | (u32::from(r != 0) << i));
        for (i, pivot) in terms.iter().enumerate() {
            let mut out = Vec::with_capacity(terms.len());
            for (j, &v) in terms.iter().enumerate() {
                let mut w = v;
                if i == j {
                    w[e] = x;
                    w[f] = y;
                } else {
                    w[d] ^= pivot[d];
                }
                if w[d] != 0 {
                    out.push(w);
                }
            }
            offer(out);
        }
    }
}

// Each u32 factor fits at most five independent matrix rows or columns.
// For unstructured shapes use a nearly square padded layout as a heuristic.
// The histogram is a diversity filter only, never an equivalence test.
type Profile = [[u8; 6]; 3];

fn profile(dims: [usize; 3], terms: &[Term]) -> Profile {
    let columns = crate::seeds::product_shape(dims)
        .map(|[_, n, p]| [n, p, p])
        .unwrap_or_else(|| dims.map(usize::isqrt));
    let mut hist = [[0; 6]; 3];
    for axis in 0..3 {
        let cols = columns[axis];
        let mask = u32::MAX >> (32 - cols);
        for term in terms {
            let r = rank(
                (0..dims[axis])
                    .step_by(cols)
                    .map(|k| (term[axis] >> k) & mask),
            );
            hist[axis][r] += 1;
        }
    }
    hist.sort_unstable();
    hist
}

#[derive(Default)]
pub(super) struct Exchange {
    // Between restarts Anchors only appends. Reconsider the prefix once
    // when the first stalled migration at this rank admits ordinary ties.
    pub(super) scanned: usize,
    stalled_at: Option<usize>,
    seen: Vec<Profile>,
}

impl Exchange {
    fn remember(&mut self, key: Profile) {
        if !self.seen.contains(&key) {
            if self.seen.len() == ELITES {
                self.seen.remove(0);
            }
            self.seen.push(key);
        }
    }

    pub(super) fn probe(
        &mut self,
        t: &TensorF2,
        schemes: &[Vec<Term>],
        best: usize,
        stagnant: bool,
    ) -> Vec<Vec<Term>> {
        if stagnant && self.stalled_at != Some(best) {
            self.scanned = 0;
            self.stalled_at = Some(best);
        }
        // An exclusion or a CPU seed can also force a migration during
        // the same plateau. Its new anchors are already eligible.
        let stagnant = self.stalled_at == Some(best);
        let mut extra = Vec::new();
        for v in &schemes[self.scanned..] {
            if v.len() > MAX_WIDTH {
                continue;
            }
            let mut first = true;
            exchanges(v, stagnant, |candidate| {
                if first {
                    self.remember(profile(t.dims, v));
                    first = false;
                }
                if extra.len() >= ELITES && candidate.len() >= best {
                    return;
                }
                let key = profile(t.dims, &candidate);
                if !self.seen.contains(&key) && check_entries(t, &candidate) {
                    self.remember(key);
                    extra.push(candidate);
                }
            });
        }
        extra
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Activity, Request,
        cuda::{Anchors, initialize, unpack, verify},
        rng::Rng,
    };
    use std::{
        collections::{BTreeMap, BTreeSet},
        time::Duration,
    };
    use sudriter_core::{Budget, generate};

    // AlphaTensor binary 4x4x4, © 2022 DeepMind Technologies Limited.
    // https://github.com/google-deepmind/alphatensor (1949163), CC BY 4.0
    // https://creativecommons.org/licenses/by/4.0/
    // Output transposed and factors packed row-major in the Round 4C control.
    const CUBE: [Term; 47] = [
        [4, 256, 19],
        [100, 2192, 24],
        [84, 1029, 20],
        [68, 3477, 16],
        [1, 1, 261],
        [257, 923, 256],
        [1281, 770, 258],
        [871, 144, 8],
        [12290, 69, 4100],
        [24578, 800, 4098],
        [8194, 885, 4096],
        [12375, 5, 4],
        [25863, 768, 2],
        [4096, 12358, 21504],
        [36872, 12290, 30210],
        [32776, 29698, 29728],
        [769, 152, 264],
        [39432, 12288, 42498],
        [2568, 12320, 43778],
        [2056, 47136, 35616],
        [32, 22720, 32912],
        [168, 20544, 49364],
        [49160, 21504, 28772],
        [49240, 1024, 100],
        [18472, 22560, 32800],
        [1024, 39426, 800],
        [136, 53320, 34000],
        [152, 36872, 3288],
        [27144, 32, 40962],
        [49320, 20480, 49252],
        [8, 4096, 31711],
        [3080, 38912, 2984],
        [4368, 14, 1024],
        [12456, 64, 49156],
        [34944, 57344, 33824],
        [3176, 2048, 168],
        [17472, 3584, 32],
        [8736, 224, 32768],
        [2, 16, 4105],
        [3224, 36864, 3240],
        [16384, 22048, 12320],
        [16, 37900, 1104],
        [920, 8, 3080],
        [4744, 12360, 33792],
        [512, 12456, 35072],
        [33816, 37890, 1056],
        [38152, 2, 1538],
    ];
    const SS: [Term; 32] = include!("../../../../tests/ss4-model.json");

    #[test]
    fn all_pivots_are_new_isolated_witnesses() {
        let t = generate::mm(4, 4, 4).unwrap();
        assert!(check_entries(&t, &CUBE) && isolated(&CUBE));
        let mut counts = BTreeMap::from([(profile(t.dims, &CUBE), 1)]);
        let mut distinct = BTreeSet::new();
        exchanges(&CUBE, false, |mut v| {
            assert_eq!(v.len(), 47);
            assert!(check_entries(&t, &v) && isolated(&v));
            assert!(v.iter().all(|w| !CUBE.contains(w)));
            assert!(v.iter().any(|w| w[..2] == [8519, 917]));
            *counts.entry(profile(t.dims, &v)).or_default() += 1;
            v.sort_unstable();
            assert!(distinct.insert(v));
        });
        assert_eq!(distinct.len(), 47);
        let mut sizes: Vec<_> = counts.into_values().collect();
        sizes.sort_unstable();
        assert_eq!(sizes, [4, 4, 4, 12, 24]);
    }

    #[test]
    fn restarts_keep_one_per_profile_and_reject_a_wrong_parent() {
        let mut t = generate::mm(4, 4, 4).unwrap();
        let req = Request {
            input: &t,
            target: 46,
            seed: Some(&CUBE),
            workers: 1,
            budget: Budget::new(1024, Duration::from_secs(2)),
            plateau: Duration::ZERO,
            activity: &Activity::default(),
        };
        let mut pool = Anchors::default();
        verify::run(
            req.start(),
            |_| panic!("unexpected reduction"),
            |best, queue| {
                for stalled in [false, true, true] {
                    let mut starts = pool.starts(&req, best, stalled, queue)?;
                    assert_eq!(starts.len(), 5);
                    assert!(starts.iter().all(|v| check_entries(&t, v)));
                    assert_eq!(
                        starts
                            .iter()
                            .map(|v| profile(t.dims, v))
                            .collect::<BTreeSet<_>>()
                            .len(),
                        5
                    );
                    // Check what the GPU actually receives, after sampling
                    // and shuffling the terms into warp slots.
                    let mut rows = vec![0; 128 * 64 * 3];
                    let mut records = vec![0; 128 * 4];
                    initialize(&mut rows, &mut records, 64, &mut starts, &mut Rng::new(47));
                    let mut landed = BTreeSet::new();
                    for row in rows.as_chunks::<{ 64 * 3 }>().0 {
                        let mut v = unpack(row, 47)?;
                        v.sort_unstable();
                        assert!(pool.schemes.contains(&v));
                        landed.insert(v);
                    }
                    assert_eq!(landed.len(), 5);
                }
                Ok(())
            },
        )
        .unwrap();
        t.bits[0] ^= 1;
        assert!(
            Exchange::default()
                .probe(&t, &[CUBE.to_vec()], 47, false)
                .is_empty()
        );
        assert!(check_entries(&generate::ss(4).unwrap(), &SS));
        exchanges(&SS, true, |_| panic!("unexpected rank-one XOR"));
    }

    #[test]
    fn isolated_profiles_share_the_original_slot_without_displacing_mobile_walks() {
        let t = generate::mm(4, 4, 4).unwrap();
        let base = CUBE.to_vec();
        let mut starts = vec![base.clone()];
        let extra = Exchange::default().probe(&t, &starts, 47, false);
        starts.extend(extra);
        starts.push(t.terms());
        assert_eq!(leading_family(&starts), 5);
        let sample = |mut starts: Vec<Vec<Term>>| {
            let mut rows = vec![0; 128 * 64 * 3];
            let mut records = vec![0; 128 * 4];
            initialize(&mut rows, &mut records, 64, &mut starts, &mut Rng::new(47));
            records
        };
        let original = sample(vec![base, t.terms()]);
        assert!(original.as_chunks::<4>().0.iter().any(|r| r[0] == 64));
        assert_eq!(sample(starts), original);
    }

    #[test]
    fn a_stalled_anchor_can_drop_empty_terms_and_submit_a_reduction() {
        let v = vec![[1, 1, 1], [1, 2, 1], [1, 4, 1]];
        let mut t = TensorF2::zero([1, 3, 1]);
        for &term in &v {
            t.add(term);
        }
        let req = Request {
            input: &t,
            target: 1,
            seed: Some(&v),
            workers: 1,
            budget: Budget::new(1024, Duration::from_secs(2)),
            plateau: Duration::ZERO,
            activity: &Activity::default(),
        };
        let mut pool = Anchors::default();
        let solution = verify::run(
            req.start(),
            |w| {
                assert!(check_entries(&t, w));
                Ok(())
            },
            |best, queue| {
                assert_eq!(pool.starts(&req, best, false, queue)?.len(), 1);
                let starts = pool.starts(&req, best, true, queue)?;
                assert_eq!(starts[0], [[1, 7, 1]]);
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(solution, [[1, 7, 1]]);
    }

    #[test]
    fn randomized_exchanges_preserve_every_coefficient() {
        let mut rng = Rng::new(0x4153_5452_4104);
        for case in 0..256 {
            let axis = case % 3;
            let mut t = TensorF2::zero([32, 5, 6]);
            let mut v = Vec::new();
            // Always exercise a hit in the chosen orientation. A pair
            // sharing the other two factors cancels in the product XOR.
            for _ in 0..1 + rng.below(24) {
                let mut w = t.dims.map(|n| ((rng.next_u64() as u32) >> (32 - n)).max(1));
                v.push(w);
                w[axis] ^= if w[axis] == 1 { 2 } else { 1 };
                v.push(w);
            }
            v.push([1 << 31, 31, 63]);
            for &w in &v {
                t.add(w);
            }
            let mut hits = 0;
            exchanges(&v, true, |w| {
                hits += 1;
                assert!(check_entries(&t, &w));
            });
            assert!(hits >= v.len());
            for w in Exchange::default().probe(&t, &[v], 32, true) {
                assert!(check_entries(&t, &w));
            }
        }
    }
}
