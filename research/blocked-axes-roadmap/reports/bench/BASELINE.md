# Sudriter Baseline Benchmark & Bottleneck Audit

- **Date (UTC):** 2027-01-02
- **Git commit:** `ecb31a1ce0cbde29f2704cccec0bb17cca9c95ec` (repo untouched, clean)
- **Binary:** `/home/user/DEV/sudriter/target/release/sudriter` (40,449,688 bytes, no CUDA in `ldd`)
- **Hardware:** AMD Ryzen 9 7950X3D 16-Core / 32-Thread, 91 GiB RAM (~69 GiB available), Linux 7.0.0-38-generic
- **Flags:** `--no-flips --threads 8` (isolated `cwd=/tmp/sudriter_bench_*`, `VISUALIS_SPOOL=/tmp/sudriter_vis_*`, cleaned up after each run)
- **Harness:** `bench_harness.py` (supports `--compare base.json after.json` for Phase 2)
- **Data files:** `baseline_8t.json`, `extra_probes_8t.json`, `frontier_diag_8t.json`

## 1. Baseline Solve Table (`--no-flips --threads 8`)

| Tensor | Dims | Exact | Cap | Limit | Verdict | Winning Rule | Solve ms | Verify ms | Root Nodes | Peak RSS | Top Rule (CPU ms) |
|---|---|---:|---:|---:|---|---|---:|---:|---:|---:|---|
| MM 2x2x2 | `[4, 4, 4]` | 7 | 6 | 5s | UNSAT | `Tight` | 0.98 | 0.26 | 88 | 7.7 MiB | `1C` (0.3) |
| MM 2x2x3 | `[4, 6, 6]` | 11 | 10 | 5s | UNSAT | `Multiplicity` | 2.56 | 1.10 | 58,964 | 7.2 MiB | `Multiplicity` (1.2) |
| MM 2x2x4 | `[4, 8, 8]` | 14 | 13 | 5s | UNSAT | `Multiplicity` | 0.57 | 0.22 | 0 | 7.1 MiB | `Multiplicity` (0.04) |
| MM 2x3x3 | `[6, 9, 6]` | 15 | 14 | 5s | UNSAT | `TightCover` | 19.25 | 6.00 | 9,957,392 | 9.7 MiB | `Labels2A` (83.2) |
| MM 2x2x5 | `[4, 10, 10]` | 18 | 15 | 5s | UNSAT | `Multiplicity` | 0.62 | 0.23 | 0 | 7.3 MiB | `Capacity` (0.1) |
| MM 2x2x5 | `[4, 10, 10]` | 18 | 16 | 5s | UNSAT | `Multiplicity` | 0.60 | 0.24 | 0 | 6.9 MiB | `Capacity` (0.1) |
| MM 2x2x5 | `[4, 10, 10]` | 18 | 17 | 5s | UNKNOWN | `TimeLimit` | 4,999.4 | — | 14,715,292 | 13.4 MiB | root `OrbitTransport` (403.0); desc `RQ` (32,044.6) |
| MM 2x2x5 | `[4, 10, 10]` | 18 | 17 | 15s | UNKNOWN | `TimeLimit` | 15,006.2 | — | 14,715,292 | 54.3 MiB | root `OrbitTransport` (399.8) |
| MM 2x3x4 | `[6, 12, 8]` | 20 | 15 | 5s | UNSAT | `Cross` | 165.71 | — | 0 | 10.2 MiB | `1C` (172.0) |
| MM 2x3x4 | `[6, 12, 8]` | 20 | 16 | 5s | UNSAT | `Tight` | 186.62 | — | 5,271,108 | 10.7 MiB | `1C` (175.0) |
| MM 2x3x4 | `[6, 12, 8]` | 20 | 17 | 5s | UNSAT | `OrbitTransport` | 2,926.63 | 14.27 | 2,541,856,691 | 18.4 MiB | `Labels2A` (17,338.7), `MixedGrid` (2,723.5) |
| MM 2x3x4 | `[6, 12, 8]` | 20 | 18 | 5s | UNKNOWN | `TimeLimit` | 4,999.4 | — | 4,582,374,243 | 10.0 MiB | **`Q4` (35,416.4), `MixedGrid` (4,932.0)** |
| MM 2x3x4 | `[6, 12, 8]` | 20 | 19 | 5s | UNKNOWN | `TimeLimit` | 4,999.3 | — | 1,707,192,830 | 9.7 MiB | **`Labels2A` (39,788.2), `MixedGrid` (4,998.7)** |
| MM 2x3x4 | `[6, 12, 8]` | 20 | 19 | 15s | UNKNOWN | `TimeLimit` | 14,999.4 | — | 4,881,597,309 | 13.2 MiB | **`Labels2A` (113,163.5), `MixedGrid` (14,188.2)** |
| MM 2x3x5 | `[6, 15, 10]` | 25 | 21 | 5s | UNSAT | `FactorRankCoverage` | 360.67 | 0.48 | 502,486 | 9.2 MiB | `Labels2A` (358.3), `RQ` (357.6), `FRC` (0.16) |
| MM 2x3x5 | `[6, 15, 10]` | 25 | 22 | 5s | UNKNOWN | `TimeLimit` | 5,000.2 | — | 13,176,157 | 56.1 MiB | root `OrbitTransport` (649.7) |
| MM 2x3x5 | `[6, 15, 10]` | 25 | 23 | 5s | UNKNOWN | `TimeLimit` | 5,000.9 | — | 5,302,009 | 27.6 MiB | root `OrbitTransport` (272.5) |
| MM 2x3x5 | `[6, 15, 10]` | 25 | 24 | 5s | UNKNOWN | `TimeLimit` | 5,000.3 | — | 24,725 | 20.9 MiB | root `OrbitTransport` (36.6); desc `RQ` (38,389.2) |
| MM 2x3x5 | `[6, 15, 10]` | 25 | 24 | 15s | UNKNOWN | `TimeLimit` | 15,006.8 | — | 24,725 | 46.7 MiB | root `OrbitTransport` (36.7) |
| MM 3x3x3 | `[9, 9, 9]` | 23 | 19 | 10s | UNSAT | `SharedProducts` | 2,460.32 | — | 0 | 95.0 MiB | `SharedProducts` (2,221.4) |
| MM 3x3x3 | `[9, 9, 9]` | 23 | 20 | 10s | UNKNOWN | `TimeLimit` | 10,010.0 | — | 0 | 65.0 MiB | root `WeightDistribution` (0.3) |
| MM 3x3x3 | `[9, 9, 9]` | 23 | 21 | 10s | UNKNOWN | `TimeLimit` | 10,007.8 | — | 0 | 46.8 MiB | root `WeightDistribution` (0.2) |
| MM 3x3x3 | `[9, 9, 9]` | 23 | 22 | 15s | UNKNOWN | `TimeLimit` | 15,040.3 | — | 0 | 133.2 MiB | root `WeightDistribution` (0.2); 5s desc `RQ` (32,521.4) |
| MM 2x4x4 | `[8, 16, 8]` | — | 20 | 5s | UNSAT | `Quotient` | 1,895.02 | — | 323,131,345 | 55.8 MiB | `1C` (7,438.5) |
| MM 2x4x4 | `[8, 16, 8]` | — | 21 | 5s | UNSAT | `OrbitTransport` | 3,081.48 | — | 779,636,166 | 53.5 MiB | `1C` (7,619.4), `MixedGrid` (2,764.2) |
| MM 2x4x4 | `[8, 16, 8]` | — | 22 | 5s | UNKNOWN | `TimeLimit` | 4,999.5 | — | 3,908,652,030 | 19.2 MiB | **`Q4` (34,067.5), `MixedGrid` (4,999.0)** |
| MM 2x4x4 | `[8, 16, 8]` | — | 23 | 5s | UNKNOWN | `TimeLimit` | 4,999.5 | — | 1,713,931,193 | 19.2 MiB | **`Labels2A` (39,961.9), `MixedGrid` (4,998.9)** |
| MM 2x4x4 | `[8, 16, 8]` | — | 24 | 5s | UNKNOWN | `TimeLimit` | 5,000.0 | — | 3,983,114 | 23.3 MiB | root `OrbitTransport` (277.1) |
| MM 2x4x4 | `[8, 16, 8]` | — | 25 | 5s | UNKNOWN | `TimeLimit` | 5,002.1 | — | 0 | 29.4 MiB | root `WeightDistribution` (1.7) |
| MM 2x4x4 | `[8, 16, 8]` | — | 26 | 5s | UNKNOWN | `TimeLimit` | 5,006.0 | — | 0 | 37.3 MiB | root `WeightDistribution` (1.7) |
| MM 2x4x4 | `[8, 16, 8]` | — | 27 | 15s | UNKNOWN | `TimeLimit` | 15,157.9 | — | 0 | 427.4 MiB | 5s desc `RQ` (29,021.9) |
| MM 4x4x4 | `[16, 16, 16]` | — | 32 | 15s | UNSAT | `InverseTriple` | 3.40 | 0.23 | 0 | 8.6 MiB | `Packing` (2.9) |
| MM 4x4x4 | `[16, 16, 16]` | — | 33 | 5s | UNSAT | `FactorRankCoverage` | 6.60 | — | 0 | 8.0 MiB | `Packing` (3.2), `FRC` (1.5) |
| MM 4x4x4 | `[16, 16, 16]` | — | 34 | 5s | UNKNOWN | `TimeLimit` | 5,005.1 | — | 0 | 75.1 MiB | 5s desc `WeightDistribution` (30,590.9) |
| MM 4x4x4 | `[16, 16, 16]` | — | 35–38 | 5s | UNKNOWN | `TimeLimit` | ~5,007 | — | 0 | 73.9–83.8 MiB | root `WeightDistribution` (~8) |
| MM 4x4x4 | `[16, 16, 16]` | — | 39 | 15s | UNKNOWN | `TimeLimit` | 15,087.1 | — | 0 | 336.9 MiB | 5s desc `WeightDistribution` (38,375.0) |
| SS4 | `[10, 10, 16]` | — | 24 | 5s | UNSAT | `Packing` | 24.30 | — | 0 | 8.0 MiB | `PuncturedCode` (9.3) |
| SS4 | `[10, 10, 16]` | — | 25 | 15s | UNSAT | `Packing` | 25.33 | 13.00 | 0 | 7.4 MiB | `PuncturedCode` (9.8) |
| SS4 | `[10, 10, 16]` | — | 26 | 15s | UNSAT | `HigherRankPricing` | 1,244.81 | 614.87 | 0 | 29.3 MiB | `HigherRankPricing` (621.6) |
| SS4 | `[10, 10, 16]` | — | 27 | 10s | UNKNOWN | `TimeLimit` | 10,009.4 | — | 0 | 96.6 MiB | 5s desc `RQ` (19,439.8, 670/887 prunes) |

## 2. `rank` Mode Lower-Bound Gap (`--no-flips --threads 8 --time-limit 5`)

| Tensor | `rank` Lower | `rank` Upper | `rank` Wall | `rank` Stop Rule | Fast `solve` UNSAT | Gap Missed |
|---|---:|---:|---:|---|---|---:|
| MM 2x3x5 | 17 | 30 | 444.4 ms | `ProofExhausted` | `cap=21` (`>= 22`) via `FactorRankCoverage` in 360.7 ms (`FRC` 0.16 ms) | 5 |
| MM 2x2x5 | 14 | 20 | 9.2 ms | `ProofExhausted` | `cap=16` (`>= 17`) via `Multiplicity` in 0.60 ms | 3 |

## 3. Root-Cause Bottlenecks

1. **`MixedGrid` root-pass starvation** (`crates/sudriter-core/src/rules/mixed_grid.rs`):
   - Triggered on **any** tensor permuted to `a+b <= 16` with `c+6 <= cap <= c+7`: hits `MM 2x3x4` (`cap=18, 19`, 4,096 cells) AND `MM 2x4x4` (`cap=22, 23`, 16,384 cells). At `cap=19` (5s/15s), `Labels2A` burns 39.8s / 113.2s CPU (1.71B / 4.88B nodes); at `cap=18` and `MM 2x4x4 cap=22`, `Q4` burns 35.4s / 34.1s CPU (4.58B / 3.91B nodes). In all 4 cases, 22 of 29 root rules are `Not reached` in 5s and the frontier stays at 1 node.
   - Exact bugs:
     - `probe_with_budget` (L136) bypasses `within_slice` when `!b.frontier && a + d <= 16` (on `[6,8,12], cap=19`, `within_slice` returns `false`: `4096 * (3937 + 32) = 16.26M > 500K`).
     - `apply` (L169) sets `per_cell = b.nodes` at root instead of `b.nodes / (m * n)` — multiplying budget by up to `16,384 × 2 passes × 3 plans`.
     - Early bailout (L214) checks `b.frontier && ... && grid.cells.iter().all(Option::is_none)`, disabled at root even when 0/4096 cells close.
     - No per-rule wall-time slice; `b.expired()` only checks the full run deadline.
   - Also slows `MM 2x3x4 cap=17` (2.72s of 2.93s) and `MM 2x4x4 cap=21` (2.76s of 3.08s).
2. **Descendant `RQ` (`RestrictedRQ`) & `WeightDistribution` CPU domination** (5s, 8 threads ≈ 40s CPU):
   - `RQ` (calling `Labels2A`): `MM 2x2x5 cap=17` = 32.0s (0/733 prunes), `MM 2x3x5 cap=24` = 38.4s (0/3,429), `MM 2x4x4 cap=27` = 29.0s (0/16,429), `MM 3x3x3 cap=22` = 32.5s (0/9,297). Contrast `SS4 cap=27`: 19.4s with 670/887 prunes.
   - `WeightDistribution`: `MM 4x4x4 cap=34` = 30.6s (0/6,655 prunes), `cap=39` = 38.4s (0/7,929 prunes).
   - Also on `MM 2x3x5 cap=21`, root `RQ` burns 357.6ms of 360.7ms before `FactorRankCoverage` wins in 0.16ms.
3. **Skipped root rules & `rank` lower-bound blind spot**:
   - `OrbitTransport` (`orbit_transport.rs:554`) rejects `s.cap > sorted[1] + sorted[2]` — skips `MM 3x3x3 (cap>=19)`, `MM 2x4x4 (cap>=17)`, `MM 4x4x4 (cap>=33)`.
   - Only `Concision`, `Capacity`, `Packing` (`checked_root_lower`), and bespoke `SharedProducts::partial` raise `root_lower` / `live.lower`. `rank` stops at `ProofExhausted` on `MM 2x3x5` (`lower=17` vs `>=22`) and `MM 2x2x5` (`lower=14` vs `>=17`).
4. **Frontier stats & memory growth**:
   - `MM 2x4x4 cap=27`: 139.7 MiB (5s) → 427.4 MiB (15s); `MM 4x4x4 cap=39`: 58.4 MiB (5s) → 336.9 MiB (15s); `MM 3x3x3 cap=22`: 133.2 MiB (15s).
   - `solve` JSON's top-level `nodes` and `cumulative.rules.by_rule` only record root-pass work; descendant CPU is only in `descendant_metrics`.
