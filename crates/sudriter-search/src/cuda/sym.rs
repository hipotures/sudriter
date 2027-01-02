//! Fast verified tensor symmetries for `Aut(T)`-conjugated restart seeds.
//! Reuses `sudriter_cert::orbit_transport::{Action, check_action}` so every
//! generator is checked for invertibility and exact tensor preservation.
use crate::rng::Rng;
use std::time::{Duration, Instant};
use sudriter_cert::{
    image,
    orbit_transport::{Action, MAX_ACTIONS, MAX_AXIS_DIM, check_action},
};
use sudriter_core::{TensorF2, Term, rank};

const DISCOVERY_LIMIT: Duration = Duration::from_millis(25);
const MAX_GENERATORS: usize = if MAX_ACTIONS < 32 { MAX_ACTIONS } else { 32 };

fn units(n: usize) -> Vec<u32> {
    (0..n).map(|i| 1 << i).collect()
}

/// Fit a linear map `rows` on mode `axis` so `src.map(axis, &rows) == *dst`.
fn fit_mode(src: &TensorF2, dst: &TensorF2, axis: usize) -> Option<Vec<u32>> {
    let n = src.dims[axis];
    let mut pivot = std::collections::BTreeMap::new();
    for x in units(n) {
        let mut v = src.contraction(axis, x);
        let mut mask = x;
        loop {
            let i = v.iter().position(|&y| y != 0)?;
            let pos = (i, v[i].trailing_zeros());
            let Some((u, add)) = pivot.get(&pos) else {
                pivot.insert(pos, (v, mask));
                break;
            };
            for (p, &q) in v.iter_mut().zip(u) {
                *p ^= q;
            }
            mask ^= add;
        }
    }
    units(n)
        .into_iter()
        .map(|x| {
            let mut v = dst.contraction(axis, x);
            let mut mask = 0;
            while let Some(i) = v.iter().position(|&y| y != 0) {
                let (u, add) = pivot.get(&(i, v[i].trailing_zeros()))?;
                for (p, &q) in v.iter_mut().zip(u) {
                    *p ^= q;
                }
                mask ^= add;
            }
            Some(mask)
        })
        .collect()
}

fn push_action(t: &TensorF2, actions: &mut Vec<Action>, action: Action) {
    if actions.len() < MAX_GENERATORS
        && check_action(t, &action).is_ok()
        && !actions.contains(&action)
    {
        actions.push(action);
    }
}

/// Discover a small, bounded set of verified `Aut(T)` generators.
pub(super) fn fast_actions(t: &TensorF2) -> Vec<Action> {
    let deadline = Instant::now() + DISCOVERY_LIMIT;
    let mut actions = Vec::new();
    // 1. Axis permutations in S_3, optionally with a single-mode linear repair.
    for perm in [
        [1u8, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
        [1, 2, 0],
        [2, 0, 1],
    ] {
        if Instant::now() >= deadline || actions.len() >= MAX_GENERATORS {
            return actions;
        }
        let order = perm.map(usize::from);
        if !(0..3).all(|d| t.dims[order[d]] == t.dims[d]) {
            continue;
        }
        let s = t.permute(order);
        if s == *t {
            push_action(
                t,
                &mut actions,
                Action {
                    perm,
                    rows: t.dims.map(units),
                },
            );
            continue;
        }
        for partner in 0..3 {
            if let Some(m_p) = fit_mode(&s, t, partner) {
                let mut rows = t.dims.map(units);
                rows[partner] = m_p;
                push_action(t, &mut actions, Action { perm, rows });
                break;
            }
        }
    }

    // 2. Elementary composite-mode block shears (generates GL_m x GL_k factors).
    for a in 0..3 {
        let n = t.dims[a];
        if !(4..=MAX_AXIS_DIM).contains(&n) {
            continue;
        }
        let b = (a + 1) % 3;
        let c = (a + 2) % 3;
        for m in 2..=n / 2 {
            if n % m != 0 {
                continue;
            }
            let k = n / m;
            for col_major in [false, true] {
                let idx = |r: usize, col: usize| if col_major { col * m + r } else { r * k + col };
                for i in 0..m {
                    for j in 0..m {
                        if i == j {
                            continue;
                        }
                        if Instant::now() >= deadline || actions.len() >= MAX_GENERATORS {
                            return actions;
                        }
                        let mut m_a = units(n);
                        for l in 0..k {
                            m_a[idx(i, l)] ^= 1 << idx(j, l);
                        }
                        let s = t.map(a, &m_a);
                        for partner in [b, c] {
                            if let Some(m_p) = fit_mode(&s, t, partner) {
                                let mut rows = t.dims.map(units);
                                rows[a] = m_a.clone();
                                rows[partner] = m_p;
                                push_action(
                                    t,
                                    &mut actions,
                                    Action {
                                        perm: [0, 1, 2],
                                        rows,
                                    },
                                );
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Equal-rank unit coordinate transpositions on small modes.
    for a in 0..3 {
        let n = t.dims[a];
        if !(2..=10).contains(&n) {
            continue;
        }
        let ranks: Vec<usize> = (0..n).map(|i| rank(t.contraction(a, 1 << i))).collect();
        let b = (a + 1) % 3;
        let c = (a + 2) % 3;
        for i in 0..n {
            for j in (i + 1)..n {
                if Instant::now() >= deadline || actions.len() >= MAX_GENERATORS {
                    return actions;
                }
                if ranks[i] != ranks[j] {
                    continue;
                }
                let mut m_a = units(n);
                m_a.swap(i, j);
                let s = t.map(a, &m_a);
                let mut found = false;
                for partner in [b, c] {
                    if let Some(m_p) = fit_mode(&s, t, partner) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a.clone();
                        rows[partner] = m_p;
                        push_action(
                            t,
                            &mut actions,
                            Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        );
                        found = true;
                        break;
                    }
                }
                if !found && t.dims[b] == n {
                    let mut m_b = units(n);
                    m_b.swap(i, j);
                    let s2 = s.map(b, &m_b);
                    if let Some(m_c) = fit_mode(&s2, t, c) {
                        let mut rows = t.dims.map(units);
                        rows[a] = m_a;
                        rows[b] = m_b;
                        rows[c] = m_c;
                        push_action(
                            t,
                            &mut actions,
                            Action {
                                perm: [0, 1, 2],
                                rows,
                            },
                        );
                    }
                }
            }
        }
    }
    actions
}

fn apply_action(action: &Action, terms: &mut [Term]) {
    let order = action.perm.map(usize::from);
    for term in terms {
        let p = order.map(|i| term[i]);
        *term = std::array::from_fn(|d| image(&action.rows[d], p[d]));
    }
}

/// Apply a short random word of verified `Aut(T)` generators to `terms`.
/// Returns `None` if no generators exist or the result equals `terms`.
pub(super) fn conjugate(actions: &[Action], terms: &[Term], rng: &mut Rng) -> Option<Vec<Term>> {
    if actions.is_empty() {
        return None;
    }
    let mut base = terms.to_vec();
    base.sort_unstable();
    for _ in 0..4 {
        let mut out = terms.to_vec();
        let steps = 1 + rng.below(3);
        for _ in 0..steps {
            apply_action(&actions[rng.below(actions.len())], &mut out);
        }
        let mut sorted = out.clone();
        sorted.sort_unstable();
        if sorted != base {
            return Some(out);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use sudriter_core::generate;

    #[test]
    fn fast_actions_conjugate_without_breaking_tensor() {
        let mut rng = Rng::new(0x91e10da5);
        for t in [
            generate::mm(3, 3, 3).unwrap(),
            generate::mm(3, 3, 4).unwrap(),
            generate::ss(4).unwrap(),
        ] {
            let actions = fast_actions(&t);
            assert!(!actions.is_empty(), "expected symmetries for {:?}", t.dims);
            let terms = if t.dims == [10, 10, 16] {
                // Standard SS4 terms are fixed by the axis swap; perturb once
                // so the test exercises conjugating an asymmetric scheme.
                let s = t.terms();
                crate::cuda::plus_perturb(&s, s.len() + 3, &mut rng).unwrap()
            } else {
                t.terms()
            };
            let conj = conjugate(&actions, &terms, &mut rng)
                .unwrap_or_else(|| panic!("no distinct conjugate for {:?} ({} actions)", t.dims, actions.len()));
            assert_eq!(conj.len(), terms.len());
            assert!(crate::check_entries(&t, &conj));
        }
    }
}
