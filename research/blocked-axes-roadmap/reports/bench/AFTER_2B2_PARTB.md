# Phase 2B.2 Part B Focused Benchmark (`6b9deee` -> `57f246e`)

- **Commit:** `57f246e` (`BranchKey::Subspace` + `GenerateSplit` + `probe_root_lower` slice + `PencilDual` descendant `gap >= 5` skip; CUDA release binary rebuilt)
- **Flags:** `--no-flips --threads 8`, isolated `/tmp/sudriter_bench_*` + `VISUALIS_SPOOL`, cleaned up.
- **Data:** `after_2b2_partb_8t.json` (compared against `after_2b_8t.json`, `after_2b_extra_8t.json`, `after_2b_ranks_8t.json`).

## 1. `rank` Mode Lower Bounds (5s, 8t, `--no-flips`)

| Tensor | `6b9deee` Lower (Wall) | `57f246e` Lower (Wall) | Upper | Gain | Verdict / Rule |
|---|---:|---:|---:|---:|---|
| MM 2x2x5 | `18` (2,755 ms) | **`18`** (3,757 ms) | 20 | EXACT | UNKNOWN (`ProofExhausted`) |
| MM 2x3x4 | `18` (2,798 ms) | **`19`** (4,456 ms) | 24 | **+1** | UNKNOWN (`ProofExhausted`) |
| MM 2x3x5 | `22` (3,220 ms) | **`23`** (4,256 ms) | 30 | **+1** | UNKNOWN (`ProofExhausted`) |

## 2. Focused Solve Probes (`6b9deee` vs `57f246e`)

| Tensor | Cap | Lim | `ckpt_v` (`57f246e`) | `expanded` (`6b9` → `57f`) | `refuted` (`6b9` → `57f`) | `RSS` MiB (`6b9` → `57f`) | `PencilDual` desc (`6b9` → `57f`: prunes/calls, ms) |
|---|---:|---:|---:|---|---|---|---|
| MM 2x3x4 | 19 | 20s *(6b9: 15s/25s)* | **6** (no split) | 46.8k/96.3k → **72.7k** | 38.4k/75.7k → **59.6k** | 150 → 164 | 0/586 (20.7s) / 0/976 (36.6s) → **0/814 (26.4s)** |
| MM 2x3x5 | 23 | 15s *(6b9: 5s)* | **6** (no split) | 17.6k → **42.1k** | 6.2k → **17.5k** | 51 → 196 | 0/423 (2.0s) → **0/559 (3.6s)** |
| MM 3x3x3 | 20 | 20s | **7 (`GenerateSplit` fired!)** | — → **74.2k** | — → **30.7k** | — → 115 | — → 32/2,167 (6.2s) |
| MM 3x3x3 | 22 | 15s *(6b9: 25s)* | **7 (`GenerateSplit` fired!)** | 167.5k (25s) → **167.7k (15s!)** | 12.3k (25s) → 2.0k (15s) | 211 → 208 | 468/23,359 (16.0s, 25s) → 207/4,880 (4.7s, 15s) |
| MM 4x4x4 | 34 | 5s | 6 | 85.9k → 47.8k | 51.3k → 15.0k | 127 → 110 | 0/976 (558ms) → **0/22,506 (403ms)** |
| MM 4x4x4 | 35 | 5s | 6 | 148.5k → **163.5k** | 2.8k → **9.2k** | 184 → 198 | 0/8,684 (**7,662ms**) → **0/13,910 (272ms, 28.2×↓)** |
| SS4 | 27 | 10s | 6 | 25.2k → 12.3k | 5.2k → 2.7k | 162 → 139 | 0/17,642 (**7,519ms**) → **85/7,749 (200ms, 37.6×↓)** |

## 3. Key Findings

1. **`rank` 3/3 confirmed**: `MM 2x2x5 >= 18` (EXACT), `MM 2x3x4 >= 19` (+1), `MM 2x3x5 >= 23` (+1), all in `< 4.5s`.
2. **`GenerateSplit` (`ckpt_v = 7`) fired on both `MM 3x3x3 cap=20 (20s)` and `cap=22 (15s)`** (note: `cap=22` expanded `167.7k` nodes in `15s` vs `167.5k` in `25s` previously). It did **not** fire on `MM 2x3x4 cap=19` or `MM 2x3x5 cap=23` (`ckpt_v = 6`, 1D covers still unblocked/preferred).
3. **`PencilDual` `gap >= 5` skip worked on `MM 4x4x4 cap=35` (28.2×↓) and `SS4 cap=27` (37.6×↓, now getting 85 prunes!)**, but **`MM 2x3x4 cap=19` still spends `26.4s` CPU in `PencilDual` (`0/814`, ~32.4ms/call)** on `gap <= 4` descendants (and `3.6s` `0/559` on `MM 2x3x5 cap=23`). Capping `PencilDual` per-call budget in `b.frontier` (e.g. `1–2ms`) or lowering `DescendantGate` threshold would recover ~26s of CPU on `MM 2x3x4 cap=19`.
