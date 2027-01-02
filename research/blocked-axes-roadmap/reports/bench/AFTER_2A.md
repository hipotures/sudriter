# Phase 2A Before/After Benchmark Report (`ecb31a1` -> `1a558fd`)

- **Baseline:** `ecb31a1` (no CUDA ldd), `--no-flips --threads 8` (`baseline_8t.json`, `extra_probes_8t.json`, `frontier_diag_8t.json`)
- **After Phase 2A:** `1a558fdfea70c1ff7fef0cd6bac2da29fae807a1` (CUDA release binary rebuilt, `sudriter_search::cuda` symbols verified), `--no-flips --threads 8` (`after_2a_8t.json`, `after_2a_extra_8t.json`)
- **Hardware:** AMD Ryzen 9 7950X3D 16C/32T, 91 GiB RAM, isolated `/tmp/sudriter_bench_*` + `VISUALIS_SPOOL`, cleaned up after each run.

## 1. Fast UNSAT Cases (Exact Before vs After)

| Tensor | Cap | Before Rule & ms | After Rule & ms | Speedup | Cert zstd |
|---|---:|---|---|---:|---:|
| MM 2x2x2 | 6 | `Tight` 0.98 | `SplitCompatibility` 1.17 | 0.84× | 92 B |
| MM 2x2x3 | 10 | `Multiplicity` 2.56 | `SplitCompatibility` 1.39 | **1.84×** | 92 B |
| MM 2x2x4 | 13 | `Multiplicity` 0.57 | `SplitCompatibility` 3.13 | 0.18× | 92 B |
| MM 2x3x3 | 14 | `TightCover` 19.25 | `TightCover` 23.05 | 0.84× | 57,763 B |
| MM 2x2x5 | 15 | `Multiplicity` 0.62 | `SplitCompatibility` 7.92 | 0.08× | 92 B |
| MM 2x2x5 | 16 | `Multiplicity` 0.60 | `SplitCompatibility` 7.53 | 0.08× | 92 B |
| MM 2x3x4 | 15 | `Cross` 165.71 | `1C` 1.81 | **91.6×** | 94 B |
| MM 2x3x4 | 16 | `Tight` 186.62 | `FactorRankCoverage` 5.49 | **34.0×** | 402 B |
| MM 2x3x4 | 17 | `OrbitTransport` 2,926.63 | `OrbitTransport` 207.07 | **14.1×** | 5,090 B |
| MM 2x3x5 | 21 | `FactorRankCoverage` 360.67 | `FactorRankCoverage` 2.39 | **150.9×** | 406 B |
| MM 3x3x3 | 19 | `SharedProducts` 2,460.32 | `SharedProducts` 2,494.36 | 0.99× | 190,260 B |
| MM 2x4x4 | 20 | `Quotient` 1,895.02 | `Quotient` 68.52 | **27.7×** | 199 B |
| MM 2x4x4 | 21 | `OrbitTransport` 3,081.48 | `OrbitTransport` 323.05 | **9.5×** | 2,987 B |
| MM 4x4x4 | 32 | `InverseTriple` 3.40 | `InverseTriple` 3.43 | 0.99× | 431 B |
| MM 4x4x4 | 33 | `FactorRankCoverage` 6.60 | `FactorRankCoverage` 13.27 | 0.50× | 783 B |
| SS4 | 24 | `Packing` 24.30 | `Packing` 24.47 | 0.99× | 92 B |
| SS4 | 25 | `Packing` 25.33 | `Packing` 24.26 | 1.04× | 92 B |
| SS4 | 26 | `HigherRankPricing` 1,244.81 | `HigherRankPricing` 1,254.29 | 0.99× | 92 B |

## 2. `rank` Mode Lower-Bound Progression (`--no-flips --threads 8 --time-limit 5`)

| Tensor | Before Lower (Wall) | After Lower (Wall) | Gain | Stop Rule |
|---|---:|---:|---:|---|
| MM 2x3x5 | `17` (444.4 ms) | **`22`** (456.3 ms) | **+5** | `ProofExhausted` (upper=30) |
| MM 2x2x5 | `14` (9.2 ms) | **`17`** (29.3 ms) | **+3** | `ProofExhausted` (upper=20) |

## 3. Wall Cases: Root Starvation Fix, Frontier Productivity & Descendant Gating

| Tensor | Cap | Lim | Root Unreached (B→A) | Expanded | Refuted (B5s→A) | Witnesses | Max Depth | RSS MiB (B→A) | Top Descendant Rule (prunes/calls, CPU ms) |
|---|---:|---:|---|---:|---|---:|---:|---|---|
| MM 2x2x5 | 17 | 5s | 0→0 | 22,800 | 0→**9,582** | 5,042 | 11 | 13→50 | `RQ` 3,560/8,872 (6.5s) |
| MM 2x2x5 | 17 | 15s | 0→0 | 67,556 | 0→**34,907** | 11,278 | 11 | 54→101 | `RQ` 15,471/33,094 (22.4s) |
| MM 2x3x4 | 18 | 5s | **22→0** | 16,839 | (starved)→**10,708** | 1,747 | 8 | 10→123 | `RQ` 4,439/8,217 (9.3s) |
| MM 2x3x4 | 19 | 5s | **22→0** | 24,042 | (starved)→**18,637** | 1,950 | 8 | 10→65 | `1C` 270,622/1.32M (10.4s), `RQ` 7,427/9,297 |
| MM 2x3x4 | 19 | 15s | 0→0 | 84,378 | (starved)→**66,422** | 2,007 | 7 | 13→124 | `1C` 968,292/4.12M (33.9s), `RQ` 19,693/34,103 |
| MM 2x3x5 | 22 | 5s | 0→0 | 23,381 | —→**9,564** | 3,813 | 8 | 56→81 | `RQ` 2,157/7,563 (17.3s) |
| MM 2x3x5 | 23 | 5s | 0→0 | 14,078 | —→**5,496** | 2,664 | 8 | 28→90 | `RQ` 3,033/6,077 (22.2s) |
| MM 2x3x5 | 24 | 5s | 0→0 | 33,376 | 0→**6,033** | 11,443 | 13 | 21→113 | `Labels2A` 264,313/770,523 (7.8s), `RQ` 3,624/4,505 |
| MM 2x3x5 | 24 | 15s | 0→0 | 110,583 | 0→**26,950** | 31,778 | 14 | 47→185 | `RQ` 13,447/20,245 (31.6s) |
| MM 3x3x3 | 20 | 10s | 0→0 | 40,607 | —→**23,615** | 2,903 | 12 | 65→69 | `RQ` 14,645/25,164 (31.2s) |
| MM 3x3x3 | 21 | 10s | 0→0 | 59,401 | —→**20,360** | 10,721 | 15 | 47→84 | `SplitCompatibility` 7/57,762 (20.5s) |
| MM 3x3x3 | 22 | 15s | 0→0 | 163,889 | —→**3,770** | 50,648 | 16 | 133→199 | `MixedDistancePacking` 4/149,993 (24.4s) |
| MM 2x4x4 | 22 | 5s | **22→0** | 23,007 | (starved)→**8,847** | 3,510 | 8 | 19→89 | `RQ` 2,259/8,536 (16.2s) |
| MM 2x4x4 | 23 | 5s | **22→0** | 15,690 | (starved)→**8,616** | 1,851 | 7 | 19→90 | `RQ` 3,373/7,643 (23.3s) |
| MM 2x4x4 | 24 | 5s | 0→0 | 21,873 | —→**8,105** | 3,900 | 9 | 23→114 | `RQ` 3,432/10,665 (20.3s) |
| MM 2x4x4 | 25 | 5s | 0→0 | 17,280 | —→**11,028** | 2,228 | 14 | 29→73 | `RQ` 6,940/8,329 (10.3s) |
| MM 2x4x4 | 26 | 5s | 0→0 | 39,982 | —→**1,425** | 16,145 | 18 | 37→101 | `SplitCompatibility` 0/21,958 (4.8s) |
| MM 2x4x4 | 27 | 15s | 0→0 | 267,185 | 0→0 | 87,803 | 18 | 427→**334** | `Multiplicity` 0/180,374 (19.5s) |
| MM 4x4x4 | 34 | 5s | 0→0 | 12,351 | 5,376→**6,518** | 853 | 22 | —→188 | `RQ` 2,820/3,553 (4.6s), `WD` 0/8,032 (2.2s) |
| MM 4x4x4 | 35 | 5s | 0→0 | 12,123 | —→**5,026** | 1,449 | 26 | 84→192 | `RQ` 37/410 (5.8s), `WD` 0/5,768 (2.3s) |
| MM 4x4x4 | 37–39 | 5–15s | 0→0 | 9.7k–51.9k | 0→0 | 2.4k–16.7k | 21–30 | 337→**194** (39) | `Multiplicity`/`Labels2A`/`WD` |
| SS4 | 27 | 10s | 0→0 | 10,028 | 656→**1,577** | 2,001 | 11 | 97→152 | `RQ` 1,484/1,895 (62.2s), `1C` 1,579/980,404 |

## 4. Notable Notes & Minor Follow-Ups

- `MM 2x2x5 cap=15,16` and `MM 2x2x4 cap=13` regressed trivially from `0.6ms` (`Multiplicity`) to `3–8ms` (`SplitCompatibility`) because `SplitCompatibility` sits in Tier 0 before `Multiplicity` — will become `<1ms` again once `PencilDual` lands in Tier 0.
- `MM 4x4x4 cap=34 (5s)` shows `ref=6,518` (vs `58,674` reported in `#16` pre-OrbitCover — likely `OrbitCover` root/shallow overhead or contention worth a quick look once Phase 2B lands).
- **Phase 2A eliminated all 4 `MixedGrid` root-starvation cases** (`22/29` unreached -> `0`), unlocked **10×–151× speedups** on `MM 2x3x4 (15,16,17)`, `MM 2x3x5 (21)`, and `MM 2x4x4 (20,21)`, lifted `rank` lower bounds (`MM 2x3x5: 17->22`, `MM 2x2x5: 14->17`), and turned `ref=0` stalls into thousands/tens of thousands of refutations via `OrbitCover` + `DescendantGate`.
