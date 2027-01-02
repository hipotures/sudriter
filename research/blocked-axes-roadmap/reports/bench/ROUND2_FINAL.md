# Sudriter Round 2 Final Benchmark Report (`ecb31a1` -> `6b9deee`)

- **HEAD:** `6b9deee` (SDT v2 Opcodes 35–40: `PencilDual`, `SubspaceConflict`, `SimultaneousLifts`, `HyperedgeConflict`, `OutputTransfer`, `SkewAugmentation` + `rank`/`solve --resume` early-close fix)
- **Binary:** `/home/user/DEV/sudriter/target/release/sudriter` (CUDA enabled; `sudriter_search::cuda` symbols verified)
- **Hardware:** AMD Ryzen 9 7950X3D (16C/32T, 91 GiB RAM)
- **Isolation:** `/tmp/sudriter_bench_r2/` + `VISUALIS_SPOOL=/tmp/sudriter_bench_r2_vis`, cleaned up after completion; repo clean.
- **Data:** `round2_8t.json`, `round2_extra_8t.json` (compared against `baseline_8t.json`, `FINAL_2B.md`, `AFTER_2B2_PARTB.md`).

## 1. Full Regression Comparison (`ecb31a1` -> `6b9deee`, `--no-flips --threads 8`)

| Tensor | Cap | Lim | Baseline (`ecb31a1`) | Round 2 (`6b9deee`) | Speedup / Status |
|---|---:|---:|---|---|---|
| MM 2x2x2 | 6 | 5s | `Tight` 1.0 ms | **`PencilDual` 0.7 ms** | 1.4× |
| MM 2x2x3 | 10 | 5s | `Multiplicity` 2.6 ms | **`PencilDual` 0.8 ms** | **3.3×** |
| MM 2x2x4 | 13 | 5s | `Multiplicity` 0.6 ms | `PencilDual` 0.8 ms | 0.8× |
| MM 2x2x5 | 15–16 | 5s | `Multiplicity` 0.6 ms | `PencilDual` 0.7 ms | ~1× |
| **MM 2x2x5** | **17** | 5s/15s | **WALL (5s/15s)** | **`PencilDual` 0.7 ms** | **CLOSED (EXACT 18!)** |
| MM 2x3x3 | 14 | 5s | `TightCover` 19.2 ms | `SimultaneousLifts` 15.7 ms | 1.2× |
| MM 2x3x4 | 17 | 5s | `OrbitTransport` 2,926.6 ms | **`SimultaneousLifts` 9.0 ms** | **325×** |
| **MM 2x3x4** | **18** | 5s | **WALL (MixedGrid)** | **`SimultaneousLifts` 8.4 ms** | **CLOSED** |
| **MM 2x3x4** | **19** | 5s/15s | **WALL (MixedGrid)** | **`SimultaneousLifts` 8.3 / 8.0 ms** | **CLOSED (EXACT 20!)** |
| MM 2x3x5 | 21 | 5s | `FRC` 360.7 ms | `FRC` 8.9 ms | **40.5×** |
| **MM 2x3x5** | **22** | 5s | **WALL (5s)** | **`SimultaneousLifts` 8.7 ms** | **CLOSED** |
| **MM 2x3x5** | **23** | 5s | **WALL (5s)** | **`SimultaneousLifts` 9.9 ms** | **CLOSED** |
| **MM 2x3x5** | **24** | 5s/15s | **WALL (5s/15s)** | **`SimultaneousLifts` 8.7 ms** | **CLOSED (EXACT 25!)** |
| MM 2x4x4 | 20 | 5s | `Quotient` 1,895.0 ms | **`SimultaneousLifts` 15.9 ms** | **119×** |
| **MM 2x4x4** | **24** | 5s | **WALL (5s)** | **`SkewAugmentation` 3.1 ms** | **CLOSED (`R >= 25`!)** |
| MM 2x4x4 | 25–27 | 5s/15s | WALL | UNKNOWN (`TimeLimit`) | Open |
| MM 3x3x3 | 19 | 10s | `SharedProducts` 2,460.3 ms | `SharedProducts` 2,508.5 ms | 1.0× |
| **MM 3x3x3** | **20** | 10s | **WALL (10s)** | **`OutputTransfer` 4,387.7 ms** | **CLOSED (`R >= 21`!)** |
| MM 3x3x3 | 21–22 | 10s/15s | WALL | UNKNOWN (`TimeLimit`) | Open |
| MM 4x4x4 | 32 | 15s | `InverseTriple` 3.4 ms | `InverseTriple` 3.5 ms | 1.0× |
| MM 4x4x4 | 39 | 15s | WALL | UNKNOWN (`TimeLimit`, 427 MiB) | Open |
| SS4 | 24–25 | 5s/15s | `Packing` 24.3 / 25.3 ms | `Packing` 25.5 / 24.3 ms | 1.0× |
| SS4 | 26 | 15s | `HigherRankPricing` 1,244.8 ms | `HigherRankPricing` 1,258.0 ms | 1.0× |

`rank --no-flips --threads 8 --time-limit 5` (Part 1 regression check):
- `MM 2x2x5`: `14` (base) → **`18` (EXACT)** (`4,381.9 ms`, `ProofExhausted`, upper=20)
- `MM 2x3x5`: `17` (base) → **`25` (EXACT)** (`4,894.3 ms`, `ProofExhausted`, upper=30)

## 2. Exact / Refutation Showcase (`--cert` + `sudriter verify` Round-Trip: 9/9 PASS)

| Tensor | Cap | Claim | Winning Rule | Solve ms | Wall ms | Cert zstd (raw) | CLI `verify` | Peak RSS |
|---|---:|---|---|---:|---:|---:|---|---:|
| MM 2x2x5 | 17 | EXACT 18 | `PencilDual` | 0.74 | 1.89 | **256 B** (912 B) | **OK** (1.97 ms) | 8.0 MiB |
| MM 2x2x6 | 20 | EXACT 21 | `PencilDual` | 0.68 | 1.82 | **262 B** (1,056 B) | **OK** (1.87 ms) | 7.8 MiB |
| MM 2x2x7 | 24 | EXACT 25 | `PencilDual` | 0.67 | 1.82 | **265 B** (1,200 B) | **OK** (1.86 ms) | 8.2 MiB |
| MM 2x3x4 | 19 | EXACT 20 | `SimultaneousLifts` | 8.80 | 10.09 | **150 B** (143 B) | **OK** (1.94 ms) | 8.8 MiB |
| MM 2x3x5 | 24 | EXACT 25 | `SimultaneousLifts` | 9.26 | 10.43 | **154 B** (180 B) | **OK** (1.85 ms) | 8.8 MiB |
| MM 2x3x6 | 29 | EXACT 30 | `SkewAugmentation` | 8.31 | 9.81 | **196 B** (388 B) | **OK** (2.02 ms) | 8.2 MiB |
| MM 2x4x4 | 24 | `R >= 25` | `SkewAugmentation` | 3.05 | 4.24 | **172 B** (260 B) | **OK** (1.85 ms) | 8.6 MiB |
| MM 3x3x3 | 20 | `R >= 21` | `OutputTransfer` | 4,456.74 | 4,469.55 | **314 B** (1,265 B) | **OK** (11.16 ms) | 10.8 MiB |
| SS4 | 26 | `R >= 27` | `HigherRankPricing` | 1,239.65 | 1,889.40 | **92 B** (39 B) | **OK** (657.04 ms) | 29.9 MiB |

## 3. End-to-End `rank` Mode with GPU (`--warmup-secs 1 --threads 8 --time-limit 5`)

| Tensor | Verdict | Winning Rule | Rank | Wall ms | GPU Flips | Cert Bytes | Peak RSS |
|---|---|---|---:|---:|---:|---:|---:|
| **MM 2x2x5** | **EXACT** | `PencilDual` | **18** | **1,003.0** | 1,627,172,558 | 256 B | 215.4 MiB |
| **MM 2x3x4** | **EXACT** | `SimultaneousLifts` | **20** | **1,012.4** | 1,780,565,421 | 148 B | 216.2 MiB |
| **MM 2x3x5** | **EXACT** | `SimultaneousLifts` | **25** | **1,012.0** | 1,741,495,120 | 152 B | 216.0 MiB |
| **MM 2x3x6** | **EXACT** | `SkewAugmentation` | **30** | **1,013.7** | 1,477,075,116 | 195 B | 220.6 MiB |

## 4. Medium / Large 30s Probes (`--no-flips --threads 8`)

| Tensor | Mode | Cap | Lim | Verdict (`rule`) | `lb` / `ub` | `exp` | `ref` | `wit` | `d` | RSS MiB | `v` | Top Bottleneck (CPU ms, prunes/calls) |
|---|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---|
| MM 2x4x4 | `solve` | 25 | 30s | UNKNOWN (`TimeLimit`) | 16 / 32 | 116,805 | 76,540 | 12,278 | 20 | 227 | 7 | root `OrbitTransport` 5.3s; desc `RQ` 45.5s (34,172/64,904) |
| MM 3x3x3 | `solve` | 21 | 30s | UNKNOWN (`TimeLimit`) | 14 / 27 | 111,442 | 44,719 | 18,403 | 15 | 145 | 7 | desc `SplitCompat` 53.0s (103/106k), **`PencilDual` 39.1s (123/3,747)** |
| MM 3x3x3 | `rank` | — | 15s | UNKNOWN (`ProofExhausted`) | **19** / 27 | 382,823 | 0 | 92,114 | 17 | 354 | 7 | `6.54s` exit; `probe_root_lower` misses `OutputTransfer` (`>= 21`) |
| MM 3x3x4 | `rank` | — | 30s | UNKNOWN (`TimeLimit`) | **25** / 36 | 3,704 | 0 | 1,304 | 9 | 16 | 7 | **`Lift` 223.2s / 240s (93% CPU, 0/5,266,353 prunes!)** |
| MM 4x4x4 | `solve` | 34 | 30s | UNKNOWN (`TimeLimit`) | 25 / 64 | 422,633 | 206,448 | 14,703 | 21 | 505 | 6 | *(vs `2A 5s`: 12k/6.5k; `2B 20s`: 338k/218k)* desc `RQ` 67.9s, `WD` 27.5s (0/274k) |
| SS4 | `solve` | 27 | 30s | UNKNOWN (`TimeLimit`) | 24 / 58 | 45,114 | 19,798 | 3,319 | 11 | 332 | 6 | *(vs `2B 10s`: 25k/5.2k)* desc `RQ` 137.4s (11,515/19,151) |

## 5. New Bottlenecks & Regressions Spotted

1. **`Lift` dominates `MM 3x3x4 rank` (93% of CPU, 0 prunes)**: `223.2s` of `240s` CPU across 8 threads (`5,266,353` calls, **0 prunes**), throttling expansion to just `3,704` nodes in 30s (`16 MiB` RSS). Gating/backing off `Lift` inside `DescendantGate` (or capping its per-call cost when `ref == 0`) should unblock `MM 3x3x4` dramatically.
2. **`OrbitTransport` precedes `OutputTransfer` on `MM 3x3x3 cap=20`**: `OrbitTransport` burns **4,235.8 ms (96.5%)** of the `4,387.7 ms` solve before `OutputTransfer` closes cleanly in `~150 ms`. Ordering/slicing `OutputTransfer` before `OrbitTransport` (and wiring `OutputTransfer` into `probe_root_lower`) will drop `MM 3x3x3 cap=20` to `~0.15s` and raise `rank MM 3x3x3` from `19` to **`21`**.
3. **`PencilDual` descendant burn confirmed on `MM 3x3x3 cap=21 (30s)`**: **`39.1s` CPU** (`123/3,747` prunes, ~10.4 ms/call), matching `@arch-researcher`'s Round 3 blueprint (`#129` lever #2: `2 ms` cap + skip 2-slice pencils at `a == 6`).
4. **No regressions on small/medium closed targets** (all 9 showcase targets verified `OK` in 1.8–657 ms; all 4 GPU end-to-end `rank` runs hit `EXACT` in `1.00–1.01s`).
