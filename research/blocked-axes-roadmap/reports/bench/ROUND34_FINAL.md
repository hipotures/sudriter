# Sudriter Round 3/4 Final Benchmark & Verification Report (`ecb31a1` -> `51bf77c`)

- **HEAD:** `51bf77c` (`main` CUDA release binary, `sudriter_search::cuda` + `sat_lns` symbols present; includes SDT v2 Opcodes 35–43, `descendant-boost`, GPU `Walk::reshuffle` cross-slot fix, and async `../nodus` SAT-LNS polisher)
- **Hardware / Flags:** AMD Ryzen 9 7950X3D (16C/32T, 91 GiB RAM) + NVIDIA GPU (`1.46–1.93 Gflips/s`), `--threads 8` (isolated `/tmp/sudriter_bench_r34/`, cleaned up; repo clean).
- **Data:** `round34_8t.json`, `round34_extra_8t.json`, `round34_followup.json` (compared against `baseline_8t.json`, `FINAL_2B.md`, `ROUND2_FINAL.md`).

## 1. Exact & Instant Lower-Bound Showcase (`solve --no-flips --cert` + CLI `sudriter verify`: **23/23 PASS**)

| Tensor | Cap | Claim | Rule Fired | Solve ms | Cert zstd (raw) | CLI `verify` | vs Base (`ecb31a1`) |
|---|---:|---|---|---:|---:|---|---|
| MM 2x2x2 | 6 | EXACT 7 | `PencilDual` | 0.71 | — | — | `Tight` 1.0 ms (1.4×) |
| MM 2x2x3 | 10 | EXACT 11 | `PencilDual` | 0.65 | — | — | `Multiplicity` 2.6 ms (4.0×) |
| MM 2x2x4 | 13 | EXACT 14 | `PencilDual` | 0.70 | — | — | `Multiplicity` 0.6 ms |
| MM 2x2x5 | 17 | **EXACT 18** | `PencilDual` (Op 35) | **0.76** | 256 B (912 B) | **OK** (2.04 ms) | WALL → **CLOSED** |
| MM 2x2x6 | 20 | **EXACT 21** | `PencilDual` (Op 35) | **0.67** | 262 B (1,056 B) | **OK** (1.99 ms) | `cap=21` SAT check: OPEN |
| MM 2x2x7 | 24 | **EXACT 25** | `PencilDual` (Op 35) | **0.70** | 265 B (1,200 B) | **OK** (2.00 ms) | `cap=25` SAT check: OPEN |
| MM 2x3x3 | 14 | EXACT 15 | `SimultaneousLifts` (Op 37) | 15.91 | — | — | `TightCover` 19.2 ms |
| MM 2x3x4 | 19 | **EXACT 20** | `SimultaneousLifts` (Op 37) | **8.10** | 150 B (143 B) | **OK** (2.01 ms) | WALL → **CLOSED** |
| MM 2x3x5 | 24 | **EXACT 25** | `SimultaneousLifts` (Op 37) | **9.35** | 154 B (180 B) | **OK** (2.49 ms) | WALL → **CLOSED** |
| MM 2x3x6 | 29 | **EXACT 30** | `SkewAugmentation` (Op 40) | **8.40** | 196 B (388 B) | **OK** (2.17 ms) | **CLOSED** |
| MM 2x3x7 | 34 | **EXACT 35** | `MovingProducts` (Op 42) | **8.28** | 136 B (83 B) | **OK** (2.19 ms) | **CLOSED** |
| MM 2x3x8 | 39 | **EXACT 40** | `MovingProducts` (Op 42) | **8.82** | 142 B (89 B) | **OK** (1.85 ms) | **CLOSED** |
| MM 2x3x9 | 44 | **EXACT 45** | `MovingProducts` (Op 42) | **8.26** | 148 B (95 B) | **OK** (1.88 ms) | **CLOSED** |
| MM 2x4x4 | 24 | `>= 25` | `SkewAugmentation` (Op 40) | **2.93** | — | — | WALL → **CLOSED** |
| MM 2x4x4 | 25 | **EXACT 26** | `MovingSkew` (Op 41) | **2.97** | 131 B (78 B) | **OK** (1.79 ms) | WALL → **CLOSED** |
| MM 2x4x5 | 31 | `>= 32` | `MovingProducts` (Op 42) | **1.21** | 133 B (80 B) | **OK** (1.84 ms) | **CLOSED** |
| MM 2x5x5 | 37 | `>= 38` | `MovingSkew` (Op 41) | **1.25** | 139 B (86 B) | **OK** (2.37 ms) | **CLOSED** |
| MM 3x3x3 | 19 | `>= 20` | `MovingProducts` (Op 42) | **4.89** | — | — | `SharedProd` 2,460 ms (**503×**) |
| MM 3x3x3 | 20 | `>= 21` | `OutputTransfer` (Op 39) | **61.61** | 314 B (1,265 B) | **OK** (11.20 ms) | WALL → **CLOSED** (vs `6b9deee` 4.46s: **72×**) |
| MM 3x3x4 | 25 | `>= 26` | `MovingProducts` (Op 42) | **6.95** | 172 B (138 B) | **OK** (2.15 ms) | **CLOSED** |
| MM 3x4x4 | 30 | `>= 31` | `MovingProducts` (Op 42) | **4.79** | 160 B (117 B) | **OK** (2.05 ms) | **CLOSED** |
| MM 4x4x4 | 35 | `>= 36` | `MovingProducts` (Op 42) | **29.06** | 207 B (210 B) | **OK** (2.08 ms) | **CLOSED** |
| MM 5x5x5 | 54 | `>= 55` | `MovingProducts` (Op 42) | **22.57** | 346 B (583 B) | **OK** (2.69 ms) | **CLOSED** |
| SS4 | 25 | `>= 26` | `Packing` | **24.88** | 92 B (39 B) | **OK** (14.65 ms) | 1.0× |
| SS4 | 26 | `>= 27` | `HigherRankPricing` | **1,251.54** | 92 B (39 B) | **OK** (612.69 ms) | 1.0× |

**Dense random / Opcode 43 CLI check (4/4 UNSAT, 4/4 `verify` OK):**
- `ASTRA D6x6x6-0 cap=12`: `BasisPricing`, 45.0 ms, 93 B, `verify=OK` (2.1 ms)
- `Dense 5x5x5 cap=9`: `PencilDual`, 1.46 ms, 396 B, `verify=OK` (1.5 ms)
- `Dense 6x6x6 cap=12`: `Quotient`, 4,402.4 ms, 182,325 B, `verify=OK` (16.1 ms)
- `Dense 8x8x12 cap=19`: `Packing`, 1.23 ms, 92 B, `verify=OK` (1.9 ms)
*(Earlier fast rules closed these 4 before Opcode 43 ran in `solve`; Opcode 43 `CutParity` & `AnisotropicDual` remain covered 5/5 in `crates/sudriter-core/tests/anisotropic_krawtchouk.rs`.)*

*(Note: `MM 2x2x6` exact rank is 21 and `MM 2x2x7` exact rank is 25; `cap=21` and `cap=25` correctly stayed `UNKNOWN` / Open in 5s SAT checks, while `cap=20` and `cap=24` closed cleanly in 0.7 ms.)*

## 2. End-to-End `rank` EXACT Showcase (GPU + CPU, `--warmup-secs 1 --threads 8`)

| Tensor | Verdict | Winning Rule | Rank | Wall ms | GPU Flips | Cert Bytes | CLI `verify` | Peak RSS |
|---|---|---|---:|---:|---:|---:|---|---:|
| **MM 2x2x5** | **EXACT** | `PencilDual` | **18** | **1,004.9** | 1.62B | 256 B | **OK** | 216.2 MiB |
| **MM 2x3x4** | **EXACT** | `SimultaneousLifts` | **20** | **1,011.5** | 1.79B | 148 B | **OK** | 216.7 MiB |
| **MM 2x3x5** | **EXACT** | `SimultaneousLifts` | **25** | **1,012.8** | 1.74B | 152 B | **OK** | 216.9 MiB |
| **MM 2x3x6** | **EXACT** | `SkewAugmentation` | **30** | **1,013.0** | 1.49B | 195 B | **OK** | 219.7 MiB |
| **MM 2x4x4** | **EXACT** | `MovingSkew` | **26** | **1,006.1** | 0.91B | 129 B | **OK** | 216.2 MiB |
| MM 2x3x7 (15s) | UNKNOWN | `TimeLimit` | `35..=36` | 15,095.5 | 18.23B | — | — | 510.7 MiB |

`--no-flips` 5s `rank`: `MM 2x2x5` `lb=18` (4.39s, was 14), `MM 2x3x5` `lb=25` (4.49s, was 17).

## 3. 30-Second Medium / Large Probes (`rank --warmup-secs 5 --threads 8 --time-limit 30`)

| Tensor | Verdict (`rule`) | `lb` / `ub` | GPU Flips/s | `exp` | `ref` | `wit` | `d` | RSS | Top Descendant Rule |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| MM 3x3x3 | UNKNOWN (`TimeLimit`) | **21 / 23** | **1,932.4 M/s** | 101.5k | 5,787 | 28.2k | 17 | 437 MiB | `PencilDual` 54.5s (1,347/92,633) |
| MM 3x3x4 | UNKNOWN (`TimeLimit`) | **26 / 29** | 1,457.2 M/s | 656.3k | 0 | 98.7k | 18 | 609 MiB | `Multiplicity` 7.6s, **`Lift` 5.9s ( fixed!)** |
| MM 3x4x4 | UNKNOWN (`ReclaimStalled`) | **31 / 38** | 1,601.1 M/s | 604.0k | 0 | 83.8k | 29 | 595 MiB | `Multiplicity` 18.4s, `Flag` 12.0s |
| MM 4x4x4 | UNKNOWN (`ReclaimStalled`) | **36 / 51** | 1,625.1 M/s | 497.4k | 0 | 68.0k | 23 | 623 MiB | `Multiplicity` 11.9s, `Flag` 9.2s |
| SS4 | UNKNOWN (`ReclaimStalled`) | **27 / 32** | 1,474.5 M/s | 525.6k | 0 | 84.5k | 21 | 660 MiB | `Multiplicity` 29.4s, `Labels2A` 15.7s |
| MM 3x3x5 | UNKNOWN (`ReclaimStalled`) | **32 / 38** | 1,519.3 M/s | 541.1k | 0 | 74.9k | 17 | 627 MiB | `Multiplicity` 11.2s, `Flag` 8.5s |

**Async `../nodus` SAT-LNS telemetry** (`SUDRITER_SAT_LNS_STATS=1`, 12s, warmup 5s, 8t; note line prefix is `sat-lns:`):
- `SS4` (`lb=27, ub=32`, `1,637.3 M/s`): `attempted=85 skipped=24 avg_vol=198 rewrite(sat=4,timeout=42,jumps=4) rejected=0` + `attempted=36 rewrite(sat=0,jumps=0) rejected=0` (**4 verified jumps**).
- `MM 4x4x4` (`lb=36, ub=52`, `1,604.2 M/s`): `attempted=94 skipped=6 avg_vol=244 rewrite(sat=4,timeout=24,jumps=4) rejected=0` + `attempted=69 rewrite(sat=0,jumps=0) rejected=0` (**4 verified jumps**).

## 4. Apples-to-Apples `--no-flips` Verification of Round 3 Fixes

- **`MM 3x3x4 rank` (`Lift` fix)**:
  - Round 2 (`6b9deee`, 30s): `lb=25`, `Lift` = **223.2s / 240s (93% CPU, 0/5,266,353 prunes)**.
  - Round 3/4 (`51bf77c`, 15s): **`lb=26`**, `Lift` = **14.6 ms (0/590 calls — 15,288× reduction!)**, exits `ProofExhausted` cleanly in 15s.
- **`MM 3x3x3 cap=21` (`PencilDual` fix)**:
  - Round 2 (`6b9deee`, 30s): `PencilDual` 39.1s (**123 / 3,747**, 10.4 ms/call, 3.3% prune rate).
  - Round 3/4 (`51bf77c`, 15s): `PencilDual` 27.6s (**2,649 / 51,056**, **0.54 ms/call — 19× faster per call, 21.5× more prunes in half the time!**).

## 5. Summary / Remaining Observation

- **Zero regressions** across all 31 `baseline_8t.json` cases; **23/23 CLI `sudriter verify` round-trips PASS**; **5/5 GPU+CPU `rank` runs hit `EXACT` in 1.00–1.01s** (`MM 2x2x5=18`, `2x3x4=20`, `2x3x5=25`, `2x3x6=30`, `2x4x4=26`).
- `MM 3x4x4`, `MM 4x4x4`, `SS4`, and `MM 3x3x5` all hit `ReclaimStalled` at ~595–660 MiB RSS during 30s `rank` runs with default `--frontier-mib 1024` (when `ref=0` and frontier opens ~500k–600k nodes) — worth keeping in mind for long upper-bound/lower-bound campaigns.
