//! Certified orbit transport for mandatory hyperplane covers (SDT opcode 34).
//!
//! No group classification is trusted. Every symmetry generator is checked for
//! invertibility and entrywise preservation of the input tensor, every orbit
//! representative is verified recursively at cap `r - 1`, and a deterministic
//! closure over the certified generators must cover every odd-parity direction
//! in the cover hyperplane.
use crate::{Step, TensorF2, directions, image, rank, valid};
use anyhow::{Context, Result, ensure};
use rayon::prelude::*;
use std::collections::VecDeque;

pub const MAX_BYTES: usize = 65_536;
pub const MAX_AXIS_DIM: usize = 16;
pub const MAX_ACTIONS: usize = 64;
pub const MAX_REPS: usize = 1024;

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Action {
    /// Axis permutation of `[0, 1, 2]` matching `TensorF2::permute`:
    /// `t.permute(perm).map(0, &rows[0]).map(1, &rows[1]).map(2, &rows[2]) == *t`.
    pub perm: [u8; 3],
    /// Invertible row masks for destination modes `0, 1, 2`.
    pub rows: [Vec<u32>; 3],
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rep {
    pub axis: u8,
    pub x: u32,
    pub proof: Step,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub mask: u32,
    pub actions: Vec<Action>,
    pub reps: Vec<Rep>,
}

impl Witness {
    pub fn pack_meta(&self) -> Result<Vec<u8>> {
        ensure!(self.actions.len() <= MAX_ACTIONS, "too many orbit actions");
        ensure!(
            !self.reps.is_empty() && self.reps.len() <= MAX_REPS,
            "invalid orbit representative count"
        );
        let mut out = Vec::new();
        out.extend_from_slice(&self.mask.to_le_bytes());
        out.push(self.actions.len() as u8);
        for action in &self.actions {
            out.extend_from_slice(&action.perm);
            for mode in &action.rows {
                ensure!((1..=32).contains(&mode.len()), "invalid orbit action rows");
                out.push(mode.len() as u8);
                for &row in mode {
                    out.extend_from_slice(&row.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(self.reps.len() as u16).to_le_bytes());
        for rep in &self.reps {
            out.push(rep.axis);
            out.extend_from_slice(&rep.x.to_le_bytes());
        }
        ensure!(out.len() <= MAX_BYTES, "orbit transport metadata too large");
        Ok(out)
    }

    pub fn unpack_meta(mut buf: &[u8]) -> Result<(u32, Vec<Action>, Vec<(u8, u32)>)> {
        ensure!(buf.len() <= MAX_BYTES, "orbit transport metadata too large");
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
            let (head, tail) = b
                .split_at_checked(n)
                .context("truncated orbit transport metadata")?;
            *b = tail;
            Ok(head)
        }
        fn u32_le(b: &mut &[u8]) -> Result<u32> {
            Ok(u32::from_le_bytes(take(b, 4)?.try_into().unwrap()))
        }
        let mask = u32_le(&mut buf)?;
        let action_count = take(&mut buf, 1)?[0] as usize;
        ensure!(action_count <= MAX_ACTIONS, "too many orbit actions");
        let mut actions = Vec::with_capacity(action_count);
        for _ in 0..action_count {
            let perm: [u8; 3] = take(&mut buf, 3)?.try_into().unwrap();
            let mut rows: [Vec<u32>; 3] = Default::default();
            for mode in &mut rows {
                let len = take(&mut buf, 1)?[0] as usize;
                ensure!((1..=32).contains(&len), "invalid orbit action rows");
                let mut v = Vec::with_capacity(len);
                for _ in 0..len {
                    v.push(u32_le(&mut buf)?);
                }
                *mode = v;
            }
            actions.push(Action { perm, rows });
        }
        let rep_count = u16::from_le_bytes(take(&mut buf, 2)?.try_into().unwrap()) as usize;
        ensure!(
            (1..=MAX_REPS).contains(&rep_count),
            "invalid orbit representative count"
        );
        let mut reps = Vec::with_capacity(rep_count);
        for _ in 0..rep_count {
            let axis = take(&mut buf, 1)?[0];
            let x = u32_le(&mut buf)?;
            reps.push((axis, x));
        }
        ensure!(buf.is_empty(), "trailing orbit transport metadata");
        Ok((mask, actions, reps))
    }
}

pub fn check_action(t: &TensorF2, action: &Action) -> Result<()> {
    let p = action.perm;
    ensure!(
        p.iter().all(|&a| a < 3) && p[0] != p[1] && p[0] != p[2] && p[1] != p[2],
        "invalid orbit axis permutation"
    );
    let order = p.map(usize::from);
    for d in 0..3 {
        let dim = t.dims[d];
        ensure!(
            t.dims[order[d]] == dim,
            "orbit action swaps axes of different dimensions"
        );
        let rows = &action.rows[d];
        ensure!(rows.len() == dim, "orbit action matrix size mismatch");
        ensure!(
            rows.iter().all(|&row| valid(row, dim)),
            "orbit action row out of range"
        );
        ensure!(
            rank(rows.iter().copied()) == dim,
            "singular orbit action matrix"
        );
    }
    let transformed = t
        .permute(order)
        .map(0, &action.rows[0])
        .map(1, &action.rows[1])
        .map(2, &action.rows[2]);
    ensure!(transformed == *t, "orbit action does not preserve tensor");
    Ok(())
}

pub fn meta_bytes(actions: &[Action], reps: &[(u8, u32)]) -> usize {
    4 + 1
        + actions
            .iter()
            .map(|a| 3 + a.rows.iter().map(|r| 1 + 4 * r.len()).sum::<usize>())
            .sum::<usize>()
        + 2
        + 5 * reps.len()
}

/// Validate that `actions` preserve `t`, `reps` are distinct valid directions
/// of matching dimension, and forward closure from `reps` under `actions`
/// covers every odd-parity direction in the hyperplane `(axis, mask)`.
pub fn verify_cover_closure(
    t: &TensorF2,
    axis: usize,
    mask: u32,
    actions: &[Action],
    reps: &[(u8, u32)],
) -> Result<()> {
    ensure!(axis < 3, "invalid orbit transport axis");
    let n = t.dims[axis];
    ensure!(
        (2..=MAX_AXIS_DIM).contains(&n) && valid(mask, n) && rank(t.contraction(axis, mask)) > 0,
        "invalid orbit transport cover"
    );
    ensure!(actions.len() <= MAX_ACTIONS, "too many orbit actions");
    ensure!(
        (1..=MAX_REPS).contains(&reps.len()),
        "invalid orbit representative count"
    );
    ensure!(
        meta_bytes(actions, reps) <= MAX_BYTES,
        "orbit transport metadata too large"
    );

    for action in actions {
        check_action(t, action)?;
    }

    let words = (1usize << n).div_ceil(64);
    let mut visited = [vec![0u64; words], vec![0u64; words], vec![0u64; words]];
    let mut queue = VecDeque::with_capacity(reps.len());

    for &(ra_u8, rx) in reps {
        let ra = ra_u8 as usize;
        ensure!(ra < 3, "invalid orbit representative axis");
        ensure!(t.dims[ra] == n, "orbit representative dimension mismatch");
        ensure!(valid(rx, n), "invalid orbit representative direction");
        let idx = rx as usize;
        let bit = 1u64 << (idx & 63);
        ensure!(
            visited[ra][idx >> 6] & bit == 0,
            "duplicate orbit representative"
        );
        visited[ra][idx >> 6] |= bit;
        queue.push_back((ra, rx));
    }

    // Forward closure under the certified invertible generators. Since every
    // generator is a bijection on the finite set of nonzero vectors, forward
    // iteration generates the full group including inverses.
    let mut transitions: [Vec<(usize, &[u32])>; 3] = Default::default();
    for action in actions {
        for dst in 0..3 {
            if t.dims[dst] == n {
                let src = action.perm[dst] as usize;
                transitions[src].push((dst, action.rows[dst].as_slice()));
            }
        }
    }
    while let Some((cur_axis, cur_x)) = queue.pop_front() {
        for &(dst, rows) in &transitions[cur_axis] {
            let next_x = image(rows, cur_x);
            let idx = next_x as usize;
            let bit = 1u64 << (idx & 63);
            if visited[dst][idx >> 6] & bit == 0 {
                visited[dst][idx >> 6] |= bit;
                queue.push_back((dst, next_x));
            }
        }
    }

    for x in directions(n, mask) {
        let idx = x as usize;
        ensure!(
            visited[axis][idx >> 6] & (1u64 << (idx & 63)) != 0,
            "uncovered hyperplane direction in orbit transport"
        );
    }
    Ok(())
}

pub(crate) fn verify(
    t: &TensorF2,
    axis: usize,
    r: usize,
    w: &Witness,
    depth: usize,
    check_child: fn(&TensorF2, usize, &Step, usize) -> Result<()>,
) -> Result<()> {
    ensure!(r > 0, "invalid orbit transport cover");
    let headers: Vec<(u8, u32)> = w.reps.iter().map(|rep| (rep.axis, rep.x)).collect();
    verify_cover_closure(t, axis, w.mask, &w.actions, &headers)?;

    // Verify all representative subproofs against their exact quotients.
    let validate_rep = |rep: &Rep| -> Result<()> {
        check_child(
            &t.quotient(rep.axis as usize, rep.x),
            r - 1,
            &rep.proof,
            depth + 1,
        )
    };
    if depth == 0 && w.reps.len() > 1 {
        w.reps.par_iter().try_for_each(validate_rep)?;
    } else {
        w.reps.iter().try_for_each(validate_rep)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode, verify_bytes};

    /// Diagonal 3×3×3 tensor: rank 3, invariant under S₃ permutations of coordinates
    /// and axis permutations. At cap = 2, every basis quotient has rank 2 > 1 (Flat).
    fn diag3() -> TensorF2 {
        let mut t = TensorF2::zero([3, 3, 3]);
        for i in 0..3 {
            t.add([1 << i; 3]);
        }
        t
    }

    #[test]
    fn certified_orbit_transport_round_trips_and_rejects_tampering() {
        let t = diag3();
        // Cycle coordinates 0 -> 1 -> 2 -> 0 simultaneously on all 3 axes.
        let cycle = vec![0b100, 0b001, 0b010];
        let action = Action {
            perm: [0, 1, 2],
            rows: [cycle.clone(), cycle.clone(), cycle],
        };
        // Cover mask h = 0b111 on axis 0 has 4 odd-parity directions:
        // {0b001, 0b010, 0b100} (one orbit of size 3) and {0b111} (fixed point).
        let w = Witness {
            mask: 0b111,
            actions: vec![action.clone()],
            reps: vec![
                Rep {
                    axis: 0,
                    x: 0b001,
                    proof: Step::Flat(0),
                },
                Rep {
                    axis: 0,
                    x: 0b111,
                    proof: Step::Flat(0),
                },
            ],
        };
        let step = Step::OrbitTransport(0, Box::new(w.clone()));
        crate::verify(&t, 2, &step).unwrap();

        let (bytes, _) = encode(&t, 2, &step).unwrap();
        let (decoded, _) = verify_bytes(&t, 2, &bytes).unwrap();
        assert_eq!(decoded, step);
        assert_eq!(decoded.name(), "OrbitTransport");
        assert_eq!(decoded.cells(), 2);

        // Negative 1: missing representative leaves 0b111 uncovered.
        let mut missing = w.clone();
        missing.reps.pop();
        assert!(crate::verify(&t, 2, &Step::OrbitTransport(0, Box::new(missing))).is_err());

        // Negative 2: non-preserving action rejected.
        let mut bad_action = w.clone();
        bad_action.actions[0].rows[0] = vec![0b011, 0b010, 0b100];
        assert!(crate::verify(&t, 2, &Step::OrbitTransport(0, Box::new(bad_action))).is_err());

        // Negative 3: singular action rejected.
        let mut singular = w.clone();
        singular.actions[0].rows[0] = vec![0b001, 0b001, 0b100];
        assert!(crate::verify(&t, 2, &Step::OrbitTransport(0, Box::new(singular))).is_err());

        // Negative 4: duplicate representative rejected.
        let mut dup = w.clone();
        dup.reps.push(dup.reps[0].clone());
        assert!(crate::verify(&t, 2, &Step::OrbitTransport(0, Box::new(dup))).is_err());

        // Negative 5: wrong axis index rejected.
        assert!(crate::verify(&t, 2, &Step::OrbitTransport(3, Box::new(w.clone()))).is_err());

        // Exact metadata byte calculation matches pack_meta().
        let headers: Vec<(u8, u32)> = w.reps.iter().map(|rep| (rep.axis, rep.x)).collect();
        assert_eq!(
            meta_bytes(&w.actions, &headers),
            w.pack_meta().unwrap().len()
        );
        verify_cover_closure(&t, 0, w.mask, &w.actions, &headers).unwrap();
        assert!(verify_cover_closure(&t, 0, 0, &w.actions, &headers).is_err());
        assert!(verify_cover_closure(&t, 0, w.mask, &w.actions, &headers[..1]).is_err());
        let mut dup_headers = headers.clone();
        dup_headers.push(headers[0]);
        assert!(verify_cover_closure(&t, 0, w.mask, &w.actions, &dup_headers).is_err());
        let mut bad_dim = headers;
        bad_dim[0].0 = 3;
        assert!(verify_cover_closure(&t, 0, w.mask, &w.actions, &bad_dim).is_err());
    }

    #[test]
    fn axis_swapping_symmetry_transports_between_modes() {
        let t = diag3();
        let swap_ab = Action {
            perm: [1, 0, 2],
            rows: [
                vec![0b001, 0b010, 0b100],
                vec![0b001, 0b010, 0b100],
                vec![0b001, 0b010, 0b100],
            ],
        };
        let cycle = vec![0b100, 0b001, 0b010];
        let rot = Action {
            perm: [0, 1, 2],
            rows: [cycle.clone(), cycle.clone(), cycle],
        };
        // Representatives live on axis 1, transported to axis 0 via swap_ab!
        let step = Step::OrbitTransport(
            0,
            Box::new(Witness {
                mask: 0b111,
                actions: vec![swap_ab, rot],
                reps: vec![
                    Rep {
                        axis: 1,
                        x: 0b001,
                        proof: Step::Flat(1),
                    },
                    Rep {
                        axis: 1,
                        x: 0b111,
                        proof: Step::Flat(1),
                    },
                ],
            }),
        );
        crate::verify(&t, 2, &step).unwrap();
    }
}
