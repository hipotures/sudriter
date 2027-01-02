# Opcode 45 ProjectionMoments — Lean 4 soundness

Commit `a5cc687826ed80adc24546f3fe3a078719fea95f` is on `origin/astra-lean-op45`, directly above `a45595d`. The isolated worktree `/home/user/DEV/astra-lean-op45` is clean. The diff adds 42 Lean files and 6,479 lines. No tracked file was edited, and main was untouched.

## Proof scope

- **§§2–4** reuse the checked rectangle quotient and bonus, including immediate exclusion below the bonus. The proof derives the jet estimates for positive moving dimension, transpose symmetry, the defect-one rank split, and the decreasing numerical cost recurrence. The grid proof includes saturation, all four pressure tests, and the guarded four-row skew test. The Segre incidence argument uses Krull height.
- **§5** proves the disjoint-support dimension bound, strip loss with a full scan over dimensions, the Griesmer and one-word bounds, both pivot orders, and induction on the minimum weight.
- **§6** derives the binary rank characters by subspace inversion, the first moment, annihilator capacity and the reverse-pair quadratic bound. The minorant is checked pointwise over all weights through the cap. The small inversion identities for dimensions through seven use kernel reduction.
- **Bridge** exports `Sudriter.projectionMoments`, `ProjectionMomentsLeaf`, `projectionMomentsTree` and `projectionMomentsRefutation` for opcode 45 and permutations 0–5.

The theorem takes a checked rectangle and arithmetic evidence after decoding. All auxiliary grid bounds follow from numerical derivations. Byte decoding, Rust execution and machine-integer overflow handling lie outside the theorem.

## Verification

- Lean 4.36.0, `lake build` succeeded with 4,810 jobs, zero errors and zero warnings. The source scan found none of the prohibited constructs.
- `#print axioms` covered 460 public theorem declarations including generated lemmas. Every result used a subset of `[propext, Classical.choice, Quot.sound]`. The temporary checks were removed before commit.
- Separate Lean examples checked the MM444 quadratic inequality at cap 38 with pair bound zero, the MM555 mean inequality at cap 58 with floor 33, a grid step, a capacity bound and the permutation-4 bridge. These exercise the stated arithmetic conditions and do not certify the full numerical tables for those examples.
- `git diff --check a45595d HEAD` passed. The remote branch hash was verified.
