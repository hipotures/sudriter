# Final CUDA + CPU Benchmark Suite — SDT v2 Opcodes `1..=45` (`cb350f8` / `14e7d19`)

- **Binary:** `/home/user/DEV/sudriter/target/release/sudriter` (CUDA release build from `cb350f8`, the last commit touching `crates/`; Lean 4 proofs complete through `14e7d19` / Opcode 45, 4,816 `lake build` jobs, standard axioms only).
- **Hardware:** NVIDIA GeForce RTX 4090 (0% util, 1 MiB idle prior to runs) + 16 physical pinned threads (`--threads 16 --pin physical`).
- **Environment:** `env -u VISUALIS_SPOOL`, `SUDRITER_SAT_LNS_STATS=1`, isolated `/tmp/sudriter_bench_op45/` working directory (cleaned up after runs; zero checkpoints left in repo).
- **Verification totals:** **20/20** Suite A lower-bound certificates `OK` (+ `SS4 cap=26` extra `OK`), **2/2** Suite B exact certificates `OK`, **8/8** Suite B emitted witnesses independently verified `SAT` (`Verified model`).

---

## 1. Suite A — Lower-Bound & Certificate Verification Matrix (20 tensors)

Flags: `rank --warmup-secs 0 --no-flips --time-limit 5 --threads 16 --pin physical`, followed by `solve --cap (lb-1) --no-flips --time-limit 5 --threads 16 --pin physical --cert ...` (since `rank` only writes `--cert` on `EXACT` closure) and independent CLI `sudriter verify --cap (lb-1) --cert ... --threads 16`.

| Tensor | Dims | `lb` | `ub` (no-flips) | `rank` ms | `rank` exp | Certified `cap` | Winning Rule | `solve` ms | Cert (zstd) | `verify` (ms) |
|---|---|---:|---:|---:|---:|---:|---|---:|---:|---|
| `MM2x2x5` | `[4, 10, 10]` | **18** | 20 | 4,394.13 | 28 | 17 | `PencilDual` (Op 35) | 1.03 | 256 B | **OK** (1.50) |
| `MM2x3x4` | `[6, 12, 8]` | **20** | 24 | 4,950.58 | 25,567 | 19 | `SimultaneousLifts` (Op 37) | 8.03 | 150 B | **OK** (1.53) |
| `MM2x3x5` | `[6, 15, 10]` | **25** | 30 | 4,522.33 | 3,046 | 24 | `SimultaneousLifts` (Op 37) | 8.55 | 154 B | **OK** (1.58) |
| `MM2x3x7` | `[6, 21, 14]` | **35** | 42 | 4,658.75 | 13,244 | 34 | `MovingProducts` (Op 42) | 7.96 | 136 B | **OK** (1.86) |
| `MM2x4x4` | `[8, 16, 8]` | **26** | 32 | 1,831.47 | 15,047 | 25 | `MovingSkew` (Op 41) | 3.51 | 131 B | **OK** (1.46) |
| `MM2x4x5` | `[8, 20, 10]` | **32** | 40 | 458.75 | 3,092 | 31 | `MovingProducts` (Op 42) | 1.54 | 133 B | **OK** (1.45) |
| `MM2x5x5` | `[10, 25, 10]` | **38** | 50 | 417.48 | 2 | 37 | `MovingSkew` (Op 41) | 1.59 | 139 B | **OK** (1.59) |
| `MM3x3x3` | `[9, 9, 9]` | **21** | 27 | 2,632.10 | 137,080 | 20 | `OutputTransfer` (Op 39) | 71.13 | 314 B | **OK** (10.52) |
| `MM3x3x4` | `[9, 12, 12]` | **26** | 36 | 648.73 | 1,875 | 25 | `MovingProducts` (Op 42) | 6.98 | 172 B | **OK** (1.72) |
| `MM3x4x4` | `[12, 16, 12]` | **32** | 48 | 499.06 | 2 | 31 | `CoupledConductors` (Op 44) | 192.62 | 200 B | **OK** (1.71) |
| `MM3x4x5` | `[12, 20, 15]` | **39** | 60 | 496.74 | 2 | 38 | `CoupledConductors` (Op 44) | 172.12 | 206 B | **OK** (1.64) |
| `MM3x5x5` | `[15, 25, 15]` | **46** | 75 | 521.91 | 2 | 45 | `ProjectionMoments` (Op 45) | 227.63 | 130 B | **OK** (1.62) |
| `MM4x4x4` | `[16, 16, 16]` | **39** | 64 | 759.06 | 2 | 38 | `ProjectionMoments` (Op 45) | 244.03 | 150 B | **OK** (2.33) |
| `MM4x4x5` | `[16, 20, 20]` | **45** | 80 | 510.72 | 2 | 44 | `ProjectionMoments` (Op 45) | 226.79 | 154 B | **OK** (1.71) |
| `MM4x5x5` | `[20, 25, 20]` | **53** | 100 | 504.28 | 2 | 52 | `ProjectionMoments` (Op 45) | 255.35 | 145 B | **OK** (4.72) |
| `MM4x4x6` | `[16, 24, 24]` | **53** | 96 | 540.91 | 2 | 52 | `ProjectionMoments` (Op 45) | 245.19 | 158 B | **OK** (3.39) |
| `MM5x5x5` | `[25, 25, 25]` | **59** | 125 | 498.04 | 2 | 58 | `ProjectionMoments` (Op 45) | 246.51 | 174 B | **OK** (3.70) |
| `MM5x5x6` | `[25, 30, 30]` | **69** | 150 | 543.98 | 2 | 68 | `ProjectionMoments` (Op 45) | 258.91 | 176 B | **OK** (4.73) |
| `SS3` | `[6, 6, 9]` | **15** | 22 | 5,000.10 | 1 | 14 | `SubspaceConflict` (Op 36) | 1,095.16 | 30,988 B | **OK** (10.94) |
| `SS4` | `[10, 10, 16]` | **26*** | 54 | 5,035.81 | 108,903 | 25 | `Packing` | 38.24 | 92 B | **OK** (14.99) |

*\*Note on `SS4`:* Under `--no-flips --time-limit 5`, `rank` stopped at `lb = 26` (`Packing`) before `HigherRankPricing` finished its `cap=26` probe (`ub=54`). Standalone `solve --cap 26 --no-flips` proves `SS4 >= 27` in `1,963.12 ms` (`HigherRankPricing`, `92 B`, `verify=OK`), matching Suite B (`lb = 27`).

---

## 2. Suite B — Full RTX 4090 GPU + 16-Thread CPU Race Probes

Flags: `rank --threads 16 --pin physical --warmup-secs 3 --time-limit 30 --frontier-mib 8192 --witness ... --cert ...`.

| Tensor | Verdict | `lb / ub` | Rule | Wall (ms) | GPU Flips | Gflips/s | Exp | Ref | Wit | Depth | Frontier (MiB) | `reclaim_stalled` | Cert / Witness Check |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `MM2x3x7` | **EXACT** | **35 / 35** | `MovingProducts` | 3,042.4 | 4.61B | 1.577 | 0 | 0 | 0 | 0 | 0.0 | false | 134 B **OK** (1.77 ms) / 35t **SAT** (3.3 ms) |
| `MM2x4x4` | **EXACT** | **26 / 26** | `MovingSkew` | 3,004.2 | 5.09B | 1.726 | 0 | 0 | 0 | 0 | 0.0 | false | 129 B **OK** (1.60 ms) / 26t **SAT** (3.2 ms) |
| `MM2x4x5` | UNKNOWN | **32 / 33** | `TimeLimit` | 30,214.8 | 44.72B | 1.619 | 616,335 | 23,385 | 169,978 | 27 | 229.7 | false | 33t **SAT** (3.8 ms) |
| `MM3x3x3` | UNKNOWN | **21 / 23** | `TimeLimit` | 30,140.4 | 55.90B | 1.927 | 202,327 | 15,037 | 58,067 | 17 | 459.6 | false | 23t **SAT** (3.4 ms) |
| `MM3x3x4` | UNKNOWN | **26 / 29** | `TimeLimit` | 30,532.7 | 41.81B | 1.459 | 1,396,343 | 0 | 198,944 | 19 | 470.9 | false | 29t **SAT** (3.4 ms) |
| `MM3x3x5` | UNKNOWN | **32 / 36** | `TimeLimit` | 30,265.8 | 42.50B | 1.524 | 755,374 | 0 | 177,370 | 25 | 350.1 | false | 36t **SAT** (3.4 ms) |
| `MM4x4x4` | UNKNOWN | **39 / 51** | `TimeLimit` | 30,577.4 | 43.59B | 1.550 | 1,067,465 | 0 | 138,956 | 23 | 1,373.9 | false | 51t **SAT** (3.5 ms) |
| `SS4` | UNKNOWN | **27 / 32** | `TimeLimit` | 30,719.6 | 38.94B | 1.461 | 1,123,608 | 0 | 167,757 | 22 | 1,583.6 | false | 32t **SAT** (3.3 ms) |

### 2.1 Async `../nodus` SAT-LNS Telemetry (`SUDRITER_SAT_LNS_STATS=1`, aggregated across logged epochs)

| Tensor | Attempted | Skipped | Avg Vol | Reduce Landed | Rewrite Jumps (SAT) | Rewrite Timeouts | Rejected |
|---|---:|---:|---:|---:|---:|---:|---:|
| `MM2x3x7` | 63 | 1 | 190 | 0 | 1 | 31 | 0 |
| `MM2x4x4` | 52 | 15 | 226 | 0 | 0 | 25 | 0 |
| `MM2x4x5` | 260 | 404 | 165–199 | 0 | 4 | 151 | 0 |
| `MM3x3x3` | 216 | 1,020 | 202–212 | 0 | 3 | 77 | 0 |
| `MM3x3x4` | 270 | 513 | 219–222 | 0 | 13 | 136 | 0 |
| `MM3x3x5` | 288 | 172 | 125–213 | 0 | 16 | 115 | 0 |
| `MM4x4x4` | 269 | 46 | 198–236 | 0 | 7 | 97 | 0 |
| `SS4` | 165 | 5,934 | 182–189 | 0 | 0 | 145 | 0 |

### 2.2 Top Descendant CPU Time Consumers (30 s probes, summed across 16 threads)

- `MM2x4x5`: `Lift` `47.3 s` (0/225k), `PencilDual` `43.1 s` (1,241/74k), `Multiplicity` `38.8 s` (65/308k), `Labels2A` `27.1 s` (**284,724**/3.82M).
- `MM3x3x3`: `PencilDual` `117.8 s` (3,997/219k), `MixedDistancePacking` `54.2 s` (0/229k), `Multiplicity` `37.3 s` (405/175k), `InverseTriple` `37.1 s` (1/152k), `Labels2A` `31.2 s` (**201,359**/4.03M).
- `MM3x3x4`: `Multiplicity` `16.2 s` (0/241k), `Lift` `14.6 s` (0/465k), `Labels2A` `9.6 s` (0/580k), `InverseTriple` `9.4 s` (0/104k), `SplitCompatibility` `7.7 s` (0/665k).
- `MM3x3x5`: `Multiplicity` `13.1 s` (0/263k), `Lift` `11.7 s` (0/225k), `Flag` `7.0 s` (0/2.23M), `InverseTriple` `6.9 s` (0/49k), `WeightDistribution` `5.8 s` (0/17k).
- `MM4x4x4`: `Multiplicity` `37.9 s` (0/470k), `Flag` `27.6 s` (0/5.90M), `Lift` `8.8 s` (0/306k), `SimultaneousLifts` `5.7 s` (0/469k), `Concision` `5.3 s` (0/6.63M).
- `SS4`: `Multiplicity` `103.6 s` (0/1.02M), `Labels2A` `47.1 s` (1,958/2.85M), `Flag` `31.1 s` (0/8.39M), `1C` `24.2 s` (732/1.92M), `Concision` `19.4 s` (1/11.17M).

---

## 3. Key Engineering & Research Takeaways (Informing Step 3)

1. **Pure-leaf Opcode 45 (`ProjectionMoments`) dominates the upper-medium frontier:** It proves `MM 3×5×5 ≥ 46`, `MM 4×4×4 ≥ 39`, `MM 4×4×5 ≥ 45`, `MM 4×5×5 ≥ 53`, `MM 4×4×6 ≥ 53`, `MM 5×5×5 ≥ 59`, and `MM 5×5×6 ≥ 69` with tiny `130–176 B` zstd certs verified in `1.6–4.7 ms`.
2. **Immediate quick win — root rule ordering:** On every `ProjectionMoments` winner (`3×5×5` through `5×5×6`), `MovingProducts` burns **`~125 ms`** and `CoupledConductors` burns **`~100 ms`** before `ProjectionMoments` closes in **`~1–2 ms`**. Moving `ProjectionMoments` ahead of `MovingProducts` / `CoupledConductors` (and capping `OrbitTransport` / `SubspaceConflict` / `HyperedgeConflict` on small roots) will slash root closure latency by **~20–100×**.
3. **Memory stability confirmed at `--frontier-mib 8192`:** Zero `reclaim_stalled` events across all 8 probes (vs `ReclaimStalled` at `~600 MiB` under default `1024 MiB` in Round 3/4). `MM 4×4×4` grew to `1,373.9 MiB` and `SS4` to `1,583.6 MiB` cleanly in 30 s.
4. **CPU frontier stalls on large open gaps:** `MM 2×4×5` (`23,385` refutations) and `MM 3×3×3` (`15,037` refutations) actively prune via `Labels2A` and `PencilDual`, whereas `MM 3×3×4`, `MM 3×3×5`, `MM 4×4×4`, and `SS4` log **`0` frontier refutations** in 30 s while burning `16–104 s` of CPU inside `Multiplicity` (`0` prunes), `Lift` (`0` prunes), and `Flag` (`0` prunes). Tighter descendant gating / skipping those rules on large gaps will free CPU for more productive work.
5. **GPU / SAT-LNS behavior:** RTX 4090 sustains **`1.46–1.93 Gflips/s`** across all 8 probes with **`0` rejected SAT-LNS rewrites** and active component jumps on `MM 3×3×5` (`16`), `MM 3×3×4` (`13`), `MM 4×4×4` (`7`), `MM 2×4×5` (`4`), and `MM 3×3×3` (`3`). By contrast, **`SS4` skipped `5,934` SAT-LNS queries and landed `0` jumps** (145 timeouts) and **`MM 4×4×4` plateaued at `51`** (vs known `47` seed), confirming that breaking `SS4 ≤ 31` and `MM 4×4×4 ≤ 46` requires structural moves beyond local `k = 7..12` rewrites.
