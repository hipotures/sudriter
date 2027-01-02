# Sudriter Final Phase 2B Benchmark Report (`ecb31a1` -> `6b9deee`)

- **Baseline:** `ecb31a1ce0cbde29f2704cccec0bb17cca9c95ec` (`baseline_8t.json`, `extra_probes_8t.json`, `frontier_diag_8t.json`)
- **Phase 2A:** `1a558fdfea70c1ff7fef0cd6bac2da29fae807a1` (`after_2a_8t.json`, `after_2a_extra_8t.json`) — MixedGrid root fix, tiered ROOTS, `probe_root_lower`, `DescendantGate`, multi-depth `OrbitCover`
- **Phase 2B (Final):** `6b9deee907802993e91dd8b709abe8d7ab5023c9` (`after_2b_8t.json`, `after_2b_extra_8t.json`, `after_2b_ranks_8t.json`) — + `OrbitCover` fix (`947e17e`), Lean+Rust `PencilDual` Op 35 (`772c302`, `737ac78`), Lean+Rust `SubspaceConflict` Op 36 (`b12c695`, `6b9deee`); CUDA release binary rebuilt (`sudriter_search::cuda` symbols verified)
- **Hardware / Flags:** AMD Ryzen 9 7950X3D (16C/32T, 91 GiB RAM), `./target/release/sudriter`, `--no-flips --threads 8`, isolated `/tmp/sudriter_bench_*` + `VISUALIS_SPOOL`, cleaned up after each run.

## 1. Closed / Fast UNSAT Ladder (Baseline vs Phase 2A vs Phase 2B)

| Tensor | Dims | Exact | Cap | Baseline (`ecb31a1`) | Phase 2A (`1a558fd`) | Phase 2B (`6b9deee`) | Verify ms | Cert zstd | Speedup vs Base |
|---|---|---:|---:|---|---|---|---:|---:|---:|
| MM 2x2x2 | `[4,4,4]` | 7 | 6 | `Tight` 0.98 ms | `SplitCompat` 1.17 ms | **`PencilDual` 0.69 ms** | 0.28 | 222 B | 1.4× |
| MM 2x2x3 | `[4,6,6]` | 11 | 10 | `Multiplicity` 2.56 ms | `SplitCompat` 1.39 ms | **`PencilDual` 0.62 ms** | 0.27 | 241 B | **4.1×** |
| MM 2x2x4 | `[4,8,8]` | 14 | 13 | `Multiplicity` 0.57 ms | `SplitCompat` 3.13 ms | **`PencilDual` 0.65 ms** | 0.26 | 248 B | 0.9× |
| MM 2x2x5 | `[4,10,10]` | 18 | 15 | `Multiplicity` 0.62 ms | `SplitCompat` 7.92 ms | **`PencilDual` 0.71 ms** | 0.25 | 258 B | 0.9× |
| MM 2x2x5 | `[4,10,10]` | 18 | 16 | `Multiplicity` 0.60 ms | `SplitCompat` 7.53 ms | **`PencilDual` 0.73 ms** | 0.24 | 256 B | 0.8× |
| **MM 2x2x5** | `[4,10,10]` | **18** | **17** | **WALL (5s/15s)** | **WALL (5s/15s)** | **`PencilDual` 0.71 ms** | 0.25 | 256 B | **>21,000× (CLOSED!)** |
| **MM 2x2x6** | `[4,12,12]` | **21** | **20** | — | — | **`PencilDual` 0.63 ms** | 0.28 | 262 B | **CLOSED!** |
| **MM 2x2x7** | `[4,14,14]` | **25** | **24** | — | — | **`PencilDual` 0.63 ms** | 0.26 | 265 B | **CLOSED!** |
| MM 2x3x3 | `[6,9,6]` | 15 | 14 | `TightCover` 19.25 ms | `TightCover` 23.05 ms | `TightCover` 33.02 ms | 5.90 | 57,763 B | 0.6× |
| MM 2x3x4 | `[6,12,8]` | 20 | 15 | `Cross` 165.71 ms | `1C` 1.81 ms | **`PencilDual` 7.98 ms** | 0.30 | 535 B | **20.8×** |
| MM 2x3x4 | `[6,12,8]` | 20 | 16 | `Tight` 186.62 ms | `FRC` 5.49 ms | `FRC` 12.59 ms | 0.24 | 402 B | **14.8×** |
| MM 2x3x4 | `[6,12,8]` | 20 | 17 | `OrbitTransport` 2,926.6 ms | `OrbitTransport` 207.1 ms | `OrbitTransport` 208.0 ms | 13.46 | 5,082 B | **14.1×** |
| **MM 2x3x4** | `[6,12,8]` | **20** | **18** | **WALL (MixedGrid)** | **WALL (5s)** | **`SubspaceConflict` 1,286.0 ms** | 3.17 | 7,486 B | **CLOSED!** |
| MM 2x3x5 | `[6,15,10]` | 25 | 21 | `FRC` 360.67 ms | `FRC` 2.39 ms | `FRC` 9.43 ms | 0.41 | 406 B | **38.2×** |
| **MM 2x3x5** | `[6,15,10]` | **25** | **22** | **WALL (5s)** | **WALL (5s)** | **`SubspaceConflict` 1,395.3 ms** | 102.79 | 28,216 B | **CLOSED!** |
| MM 2x4x4 | `[8,16,8]` | — | 20 | `Quotient` 1,895.0 ms | `Quotient` 68.5 ms | `Quotient` 66.8 ms | 6.56 | 199 B | **28.4×** |
| MM 2x4x4 | `[8,16,8]` | — | 21 | `OrbitTransport` 3,081.5 ms | `OrbitTransport` 323.0 ms | `OrbitTransport` 334.2 ms | 3.59 | 2,987 B | **9.2×** |
| **MM 2x4x4** | `[8,16,8]` | — | **22** | **WALL (MixedGrid)** | **WALL (5s)** | **`SubspaceConflict` 2,415.4 ms** | 72.41 | 5,100 B | **CLOSED!** |
| MM 3x3x3 | `[9,9,9]` | 23 | 19 | `SharedProducts` 2,460.3 ms | `SharedProducts` 2,494.4 ms | `SharedProducts` 2,508.7 ms | 247.41 | 190,260 B | 1.0× |
| MM 4x4x4 | `[16,16,16]` | — | 32 | `InverseTriple` 3.40 ms | `InverseTriple` 3.43 ms | `InverseTriple` 3.69 ms | 0.28 | 431 B | 0.9× |
| MM 4x4x4 | `[16,16,16]` | — | 33 | `FRC` 6.60 ms | `FRC` 13.27 ms | `FRC` 12.63 ms | 1.82 | 783 B | 0.5× |
| SS4 | `[10,10,16]` | — | 24 | `Packing` 24.30 ms | `Packing` 24.47 ms | `Packing` 24.25 ms | 13.35 | 92 B | 1.0× |
| SS4 | `[10,10,16]` | — | 25 | `Packing` 25.33 ms | `Packing` 24.26 ms | `Packing` 25.57 ms | 12.91 | 92 B | 1.0× |
| SS4 | `[10,10,16]` | — | 26 | `HigherRankPricing` 1,244.8 ms | `HigherRankPricing` 1,254.3 ms | `HigherRankPricing` 1,231.6 ms | 600.46 | 92 B | 1.0× |

**Highest fast UNSAT lower bounds raised:**
- `MM 2x2x5`: `>= 17` → **`>= 18` (EXACT!)** (+1, closed in 0.71 ms)
- `MM 2x2x6`: **`>= 21` (EXACT!)** (closed in 0.63 ms)
- `MM 2x2x7`: **`>= 25` (EXACT!)** (closed in 0.63 ms)
- `MM 2x3x4`: `>= 18` → **`>= 19`** (+1, closed in 1.29 s)
- `MM 2x3x5`: `>= 22` → **`>= 23`** (+1, closed in 1.40 s)
- `MM 2x4x4`: `>= 22` → **`>= 23`** (+1, closed in 2.42 s)

## 2. `rank` Mode Lower Bounds (`--no-flips --threads 8 --time-limit 5`)

| Tensor | Baseline | Phase 2A | Phase 2B | Upper | Wall ms (2B) | Note |
|---|---:|---:|---:|---:|---:|---|
| MM 2x2x5 | 14 (9 ms) | 17 (29 ms) | **`18` (EXACT!)** | 20 | 2,754.6 | `ProofExhausted` |
| MM 2x3x4 | — | — | `18` | 24 | 2,798.4 | `ProofExhausted`; misses `19` due to tighter `probe_root_lower` slice (`solve cap=18` takes 1.29s) |
| MM 2x3x5 | 17 (444 ms) | 22 (456 ms) | `22` | 30 | 3,220.0 | `ProofExhausted`; misses `23` due to tighter `probe_root_lower` slice (`solve cap=22` takes 1.40s) |

## 3. Open / Deep Probes (5–25s, Showing `947e17e` `OrbitCover` Fix Impact)

| Tensor | Cap | Lim | Verdict (`rule`) | Expanded | Refuted | Witnesses | Max Depth | RSS MiB | Desc Top-10 CPU / Budget |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| MM 2x3x4 | 19 | 5s | UNKNOWN (`TimeLimit`) | 6,995 | 5,024 | 626 | 7 | 38 | 22.5s / 40s (56%) |
| MM 2x3x4 | 19 | 15s | UNKNOWN (`TimeLimit`) | 46,806 | 38,365 | 2,454 | 8 | 150 | 119.7s / 120s (100%) |
| MM 2x3x4 | 19 | 25s | UNKNOWN (`TimeLimit`) | 96,265 | 75,693 | 2,259 | 8 | 150 | 216.8s / 200s (108%) |
| MM 2x3x5 | 23 | 5s | UNKNOWN (`TimeLimit`) | 17,633 | 6,174 | 3,798 | 9 | 51 | 26.7s / 40s (67%) |
| MM 2x3x5 | 24 | 5s | UNKNOWN (`TimeLimit`) | 16,219 | 2,483 | 5,712 | 14 | 61 | 20.8s / 40s (52%) |
| MM 2x3x5 | 24 | 15s | UNKNOWN (`TimeLimit`) | 41,693 | 27,461 | 5,315 | 15 | 86 | 119.3s / 120s (99%) |
| MM 2x4x4 | 23 | 5s | UNKNOWN (`TimeLimit`) | 6,844 | 3,682 | 758 | 7 | 58 | 29.0s / 40s (73%) |
| MM 2x4x4 | 24–26 | 5s | UNKNOWN (`TimeLimit`) | — | — | — | — | 42–51 | root `OrbitTransport` ~2.5s |
| MM 2x4x4 | 27 | 15s | UNKNOWN (`TimeLimit`) | — | 0 | — | — | 422 | root `OrbitTransport` 3.0s |
| MM 3x3x3 | 20–21 | 10s | UNKNOWN (`TimeLimit`) | — | — | — | — | 70–71 | root `SubspaceConflict` 0.6–2.2s |
| MM 3x3x3 | 22 | 15s | UNKNOWN (`TimeLimit`) | — | — | — | — | 117 | root `SubspaceConflict` 0.7s |
| MM 3x3x3 | 22 | 25s | UNKNOWN (`TimeLimit`) | 167,453 | 12,310 | 50,200 | 16 | 211 | 197.3s / 200s (99%) |
| **MM 4x4x4** | **34** | **5s** | UNKNOWN (`TimeLimit`) | **85,870** *(2A: 12,351)* | **51,327** *(2A: 6,518)* | 4,443 | 18 | **127** *(2A: 188)* | **89%** *(2A: 43%)* |
| MM 4x4x4 | 34 | 20s | UNKNOWN (`TimeLimit`) | 337,900 | 218,075 | 13,007 | 19 | 424 | 159.2s / 160s (99%) |
| MM 4x4x4 | 35 | 5s | UNKNOWN (`TimeLimit`) | **148,513** *(2A: 12,123)* | 2,769 | 26,266 | 26 | 184 | 59% *(2A: 50%)* |
| MM 4x4x4 | 37–38 | 5s | UNKNOWN (`TimeLimit`) | 135k–144k | 0 / 557 | 40k–44k | 22–25 | 159–224 | 23%–69% |
| MM 4x4x4 | 39 | 15s | UNKNOWN (`TimeLimit`) | — | 0 | — | — | 426 | root `OrbitTransport` 0.34s |
| MM 4x4x4 | 39 | 25s | UNKNOWN (`ReclaimStalled`) | 651,961 | 0 | 92,478 | 30 | 434 | stopped at 18.8s (25%) |
| **SS4** | **27** | **10s** | UNKNOWN (`TimeLimit`) | **25,167** *(2A: 10,028)* | **5,183** *(2A: 1,577)* | 4,689 | 12 | 162 | 126.7s / 80s (nested `RQ`) |

## 4. Follow-Up Tuning Opportunities Observed

1. **`probe_root_lower` slice for `SubspaceConflict`**: `solve` closes `MM 2x3x4 cap=18` (1.29s) and `MM 2x3x5 cap=22` (1.40s), yet `rank` (`--time-limit 5`) returns `lower=18` and `lower=22` instead of `19` and `23`. Raising `SubspaceConflict`'s `probe_root_lower` budget slightly (e.g. `min(remaining/2, 2.5s)`) will capture both +1 bounds in `rank`.
2. **Descendant `PencilDual` gating on `gap >= 5`**: on `MM 2x3x4 cap=19 (25s)`, `PencilDual` spent `36.6s` CPU with `0/976` prunes (`root`: `2.1s`), and on `MM 4x4x4 cap=35 (5s)` spent `7.7s` with `0/8,684` prunes.
3. **Root `OrbitTransport` + `SubspaceConflict` combined time on 5s runs**: each takes up to `2.4–3.0s` on open caps, leaving little time for the frontier on short `5s` timeouts (`15–25s` runs spend `99%+` CPU in frontier cleanly).
4. **Next frontier target (Phase 2B.2 Part B)**: multi-depth `BranchKey::Subspace` DAG to attack `MM 2x3x4 (cap=19)`, `MM 2x3x5 (cap=23)`, `MM 2x4x4 (cap=23)`, and `MM 3x3x3 (cap=20..22)`.
