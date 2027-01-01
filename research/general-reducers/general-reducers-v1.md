# General binary tensor reducers, verification report v1

The production code is at `66d589a` on main. The reference revision is `f40a1da` with 26 rules. Revisions `0695151` and `39ebe05` add research controls and a standalone example exporter. All six production rules use binary tensor coefficients and general rank and support conditions. The engine can miss a proof when shape filters, search windows, work limits or a timeout stop a search.

## Production results

The release executable was built with CUDA support. These runs used four threads, disabled constructive flips and used a fresh directory for each batch. Each reported exclusion was obtained at the root and checked again with the separate `sdt-check` executable. Times are single-run wall times reported by the CLI. MM dimensions denote the three multiplication parameters.

| Input | Excluded cap | Lower bound | Deciding rule | Wall ms | SDT bytes | Replay ms |
|---|---:|---:|---|---:|---:|---:|
| MM 3×3×3 | 18 | 19 | FactorRankCoverage | 5.08 | 395 | 0.11 |
| MM 3×3×4 | 23 | 24 | FactorRankCoverage | 5.16 | 479 | 0.13 |
| MM 3×4×4 | 25 | 26 | FactorRankCoverage | 6.86 | 732 | 0.25 |
| MM 4×4×4 | 32 | 33 | InverseTriple | 8.04 | 431 | 0.06 |
| MM 4×4×4 | 33 | 34 | FactorRankCoverage | 11.88 | 783 | 1.37 |
| MM 5×5×5 | 53 | 54 | FactorRankCoverage | 2314.10 | 1486 | 767.99 |
| SS4 control | 23 | 24 | Packing | 22.87 | 92 | 7.98 |
| SS4 control | 26 | 27 | HigherRankPricing | 1917.04 | 92 | 622.76 |

The SS4 decisions used existing rules. Fresh three-second tests at cap 34 for MM 4×4×4 and cap 27 for SS4 returned UNKNOWN. Each fresh solve reports its own lower bound. The general reductions do not establish 39 for MM 4×4×4.

## What changed

Each row names the Rust file stem under both `crates/sudriter-core/src/rules/` and `crates/sudriter-cert/src/`. Its integration tests are in `crates/sudriter-core/tests/`. Under `lean/Sudriter/`, each name has a new file in `Rules/` and a matching new `<Name>Bridge.lean`. The bridge exports the indicated theorem and the corresponding `Tree` and `Refutation` theorems in the Sudriter namespace.

| SDT v2 | Name | Rust stem | Lean foundation | Main theorem | Commit |
|---:|---|---|---|---|---|
| 27 | InverseTriple | inverse_triple | InnerInverse, TriplePrices | inverseTriple | 0454fec |
| 28 | FactorRankCoverage | factor_rank_coverage | BlockRank, Coverage | factorRankCoverage | f8a3ca6 |
| 29 | KoszulPacking | koszul_packing | ExteriorRank | koszulPacking | 44b6dac |
| 30 | DisjointSupport | disjoint_support | DisjointWeights | disjointSupport | ae4380d |
| 31 | WeightDistribution | weight_distribution | RankDistribution | weightDistribution | 942470d |
| 32 | IntegerCuts | integer_cuts | CutRounding | integerCuts | 66d589a |

* InverseTriple checks three inner inverse equations, the additive relation and a weighted budget on all local factors. The search also proposes masks from binary field multiplication.
* FactorRankCoverage checks one restricted proof, invertible maps preserving the entire tensor, the block rank and coverage of all high-cost factors. The finite walk may repeat projections. It makes no orbit classification assumption. Symmetry discovery depends on the basis. Replay can enumerate factors in up to 25 coordinates.
* KoszulPacking computes an exterior flattening and checks the local peak over all binary evaluations on three or five masks. The search uses coordinate windows and matrices with at most 128 rows and columns.
* DisjointSupport checks both annihilating sections with flattening or uniform capacity proofs. It charges one extra active position per side that cannot be tight. Search is limited to ten mask coordinates and at most six annihilators per side.
* WeightDistribution uses bounded simplex search to propose a radial score. Replay recomputes all ranks, suffix maxima, the strict negative margin and every transform coefficient with integer arithmetic. The limit is 16 mask coordinates and cap 40. A redundancy heuristic skips expensive calls. A regression test caught a superfluous call on a large resumed root before this filter was tightened.
* IntegerCuts checks one round on lines and optionally a second on planes of up to seven mask coordinates. Its Lean theorem permits general nonnegative combinations. The production search uses unit prices.

Only eight existing files changed. The certificate library, proof tree and codec gained modules, variants and branches. The engine registry, root pass and child scan gained entries in the order shown. The graph counts the child of opcode 28. The manifest reader preserves previous slots and defaults the added ones. Only two existing lines were replaced, the registry lengths 26 → 32 and 21 → 27. All original reducer files, SDT branches including 19 and 20, and Lean files are unchanged. No writes went to the main runs directory. The latest metadata change there preceded the baseline measurement.

## Measurements and verification

The matched probe in `compare.rs` ran 140 case and cap combinations at 100 ms per pass. The original dispatcher returned 29 exclusions, 2 models, 89 open and 20 timed out. The final dispatcher returned 55 exclusions, 2 models, 62 open and 21 timed out. All original decisions were retained. InverseTriple made 14 additional cuts, FactorRankCoverage 6 and WeightDistribution 6. The extra timeout was MM 5×5×5 at cap 53, certified in the longer CLI test. Process CPU increased from 6.723 s to 7.031 s for the batch. These timings do not establish an overall speedup on long searches.

The following separate, deliberately selected samples measure applicability. The denominators include only the rows for which each independent prototype proposed a bound. Every proposed cut replayed with the production rule. Marginal counts use the previous dispatcher on the same input and cap, excluding its timeouts. The columns must not be added to the 140-row results.

| Probe | Replayed | Additional cuts |
|---|---:|---:|
| koszul.rs | 380 | 61 |
| disjoint.rs | 129 | 40 |
| spectrum.rs | 216 | 63 |
| rounding.rs | 245 | 120 |

The rounding sample includes 53 extra cuts requiring the second round. The weight sample includes six first quotients of MM 3×4×4 and 4×4×4.

The BFS oracle covered all 256 binary 2×2×2 inputs, all 4096 binary 2×2×3 inputs in three orientations and a deterministic sample of 4096 binary 3×3×2 inputs in three orientations. All caps through the elementary coordinate bound were tested. Each rule received 148736 calls. There were 892416 calls, 167403 verified exclusions and zero false cuts. The exclusion counts in opcode order were 76272, 0, 68229, 7740, 7422 and 7740. The automatic coverage search skips these tiny layouts. A separate small witness and the MM tests exercise its acceptance path.

The release workspace suite passed 266 tests and its two opt-in gates passed separately. The six integration binaries contributed 18 tests. These cover corrupted frames and failed arithmetic and geometric conditions. The suite also checked old SDT fixtures and restored a real 18-slot manifest. The standalone verifier accepted all six exported SDT examples and rejected every mismatched cap.

Lean 4.36.0 with the existing Mathlib installation completed 3970 build jobs. The repository formal audit reported 32 mirrored rules and 86 checked theorems. The audit executable was compiled from unchanged `tests/formal.rs` with the disposable manifest directory under `target/general-reducers/formal.mHu7BV`. Its output went to `formal.mHu7BV/out`. A separate forbidden-token scan and `#print axioms` covered all 36 new theorems in all 20 new files. Each reported only propext, Classical.choice and Quot.sound. Lean checks the mathematical implications for the supplied evidence. The Rust decoder and finite computations are independently tested implementations of those checks.

## Research controls

The pencil oracle in `extensions.rs` computed all 262144 binary 3×3×2 ranks by BFS. In 7056 cases the exact rank exceeded the maximum of flattenings and the two-dimensional mask average. Cross already closed all 7056. Enumerating 3432 multisets of up to seven points on each of two samples of 4096 tensors gave no extra production cuts. Exact pencil restrictions strengthened 220 geometric bounds on 3×3×3. The existing dispatcher closed them all. Pencil classification, additional finite geometry rules, Schrijver SDP and Ingleton cuts remain outside production. A single-axis multiset already defines a real binary code and a representable matroid. Further tests should target constraints coupling different axes.

## Replay

From the repository root, build the checker with `cargo build --release --locked -p sudriter-cert --bin sdt-check`. For the accompanying archive, set `bundle` to the extracted directory and run the following command block.

```sh
while read -r name cap; do
    target/release/sdt-check "$bundle/examples/$name.json" "$cap" "$bundle/examples/$name.sdt.zst" || exit 1
done < "$bundle/examples/caps.txt"
target/release/sdt-check "$bundle/cli/mm444.json" 33 "$bundle/cli/mm444.sdt.zst"
```

The archive includes the raw theorem dependency list, the freeze diff, measurements, and the eight production exclusions. To regenerate the research programs use the release rlibs as in README.md. The example exporter additionally requires the serde_json rlib. Compile the four focused probes with `--cfg replay` to require independent production verification.
