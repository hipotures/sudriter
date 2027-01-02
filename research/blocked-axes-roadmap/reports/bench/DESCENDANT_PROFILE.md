# Descendant Frontier & Contract-Test Audit

- **Source:** `--debug=<file.json.zst>` runs (5s wall, `--no-flips --threads 8`, `ecb31a1`) + static scan of `crates/` test suites.
- **Note:** `--debug` caps saved samples at 32 per rule; `hits` is `None` in `--debug` summary (use `descendant_metrics` in `frontier_diag_8t.json` for exact prune counts).

## 1. Why `RQ` (`RestrictedRQ`) & `WeightDistribution` Miss on MM vs Hit on SS4

| Tensor & Cap | `RQ` `sum_dim_drop` | `RQ` `gap = cap − c` | `RQ` Top Shapes | `RQ` Prunes (5s baseline) | `Labels2A` `gap` & Sample Outcomes | `WD` Top Shapes / Prunes |
|---|---:|---:|---|---|---|
| MM 2x2x5 `cap=17` | 1 | **6** (32/32) | `[4,9,10] cap=16` (32/32) | 0 / 733 (32.0s) | `gap=5`: 32/32 Open (`[4,8,10] cap=15`) | `[4,9,10] cap=16` (0/512) |
| MM 2x3x5 `cap=24` | 4–6 | **6** (31/32), 5 (1/32) | `[3,9,14] cap=20` (30/32) | 0 / 3,429 (38.4s) | `gap=5`: 24 Model, 8 Open, **0 Excl** | `[4,9,15] cap=21` (11/19), `[3,8,15] cap=19` (5/19) |
| MM 3x3x3 `cap=22` | 7–9 | **6** (32/32) | `[3,8,9] cap=15` (23/32), `[2,8,8] cap=14` (5/32) | 0 / 9,297 (32.5s) | `gap=5`: 28 Model, 4 Open, **0 Excl** | `[3,8,9] cap=15`, `[3,9,9] cap=16`, `[7,9,9] cap=20` (0) |
| MM 4x4x4 `cap=34` | 20–22 | **3** (29/32), 4 (1), 6 (2) | `[3,9,15] cap=18` (29/32) | (few calls yet) | `gap=2..3`: 6 Excl, 21 Open, 5 Model | **`[15,16,16] cap=33` (8/32), `[14,16,16] cap=32` (5/32)** — 0 / 6,655 (30.6s) |
| SS4 `cap=27` | 8–10 | **3** (31/32), 4 (1/32) | `[3,9,15] cap=18` (19/32), `[3,9,14] cap=17` (10/32) | **670 / 887** (19.4s), sample 9/32 Excl | `gap=2`: **13 Excl**, 17 Model, 2 Open | `[8,10,16] cap=25` (18/32), `[9,10,16] cap=26` (8/32) — 0 / 344 |

**Key phase transition:**
- Every MM tensor where `RQ` stalls has `gap = cap − c == 6` (so child `Labels2A` runs at `gap == 5`, `full = 2^5 = 32` affine subspaces -> blows up / 0 exclusions).
- `SS4 cap=27` (and deep `MM 4x4x4 cap=34`) runs `RQ` at `gap == 3` (child `Labels2A` at `gap == 2`, `full = 4`) and gets high exclusion rates (9/32 sampled, 670/887 total on SS4!).
- `WeightDistribution::seek` loops over all `2^d[a] - 1` contractions (up to `65,535` 16×16 F2 ranks per call) at shallow `sum_dim_drop = 1..2` on `MM 4x4x4` (`[15,16,16] cap=33`, `[14,16,16] cap=32`) and `SS4` (`[9,10,16] cap=26`, `[8,10,16] cap=25`) with 0 prunes.

## 2. Depth 1–10 Symmetry & `OrbitCover` Threshold Guidance

- **`cap <= sorted[1] + sorted[2]` eligibility on sampled descendants:**
  - `MM 2x2x5 cap=17`: 32/32 across all rules (`[4,9,10] cap=16`).
  - `MM 2x3x5 cap=24`: 32/32 across all rules (`[3,9,14] cap=20`).
  - `MM 3x3x3 cap=22`: 32/32 on `RQ`/`Labels2A`/`Quotient`/`Q4`/`SplitCompatibility` (`29/32` on `WD`).
  - `MM 4x4x4 cap=34`: 32/32 on `RQ`/`Labels2A`/`Quotient`/`Q4`/`SplitCompatibility` (`24/32` on `WD` — `[15,16,16] cap=33` exceeds `16+16=32`).
  - `SS4 cap=27`: 32/32 across all rules.
- **Unit-contraction-rank uniformity (residual symmetry proxy, `(dim, min_rk, max_rk, distinct_ranks)`):**
  - `MM 2x2x5 cap=17` (`d=1`, `[4,9,10]`): `[(4,5,5,1), (9,2,2,1), (10,2,2,1)]` — all 3 axes uniform! (Note `blocked_axes=[True, False, False]`, so `d=1` came from axes B/C; dim 4 cover width is only `2^3 = 8`.)
  - `MM 2x3x5 cap=24` (`d=2..3`, `[3,8,15]`): `[(3,8,8,1), (8,3,3,1), (15,1,2,2)]` — dims 3 & 8 uniform! At `d=5` (`[3,9,14]`): dims 9 & 14 have 1–2 rank classes.
  - `MM 3x3x3 cap=22` (`d=2`, `[7,9,9]`): `[(7,3,6,2), (9,3,3,1), (9,3,3,1)]`; deep `d=7` (`[2,8,8]`): `[(2,3,5,2), (8,1,1,1), (8,1,1,1)]`.
  - `MM 4x4x4 cap=34` (`d=1`, `[15,16,16]`): `[(15,4,8,2), (16,4,4,1), (16,4,4,1)]` — both dim-16 axes uniform, `cap=33 > 16+16=32`!
  - `SS4 cap=27` (`d=1`, `[9,10,16]`): `[(9,4,9,3), (10,4,7,3), (16,4,4,1)]`; deep `d=9` (`[3,9,15]`): `[(3,6,9,2), (9,2,3,2), (15,2,3,2)]`.
- **Implication for Phase 2A.3 `OrbitCover`:**
  - Shallow nodes (`sum_dim_drop <= 3..5`) retain strong symmetry (1–2 distinct unit-contraction ranks on 2+ axes), which is easy to pre-screen cheaply before invoking full symmetry discovery (`discover_actions` / `orbit_count < 2^(n-1)`).
  - Deeper nodes that close leaves sit at `min_dim = 2..3` (where `OrbitCover` adds little over width 2–4), so focus `OrbitCover` on nodes with `min_dim >= 4` (or `cover_width >= 8`) and uniform/low-diversity unit-rank signatures.
  - Relaxing `cap <= sorted[1] + sorted[2]` helps root/shallow symmetric nodes like `MM 4x4x4 [15,16,16] cap=33` and `MM 3x3x3 cap=20..22`, provided gating checks discovered symmetry compression (`orbit_count < 2^(n-1)`) rather than running blindly on random high-cap tensors.

## 3. Contract / Test Checklist Sent to `@rust-engine-fast` (#11)

- Keep `RuleId` discriminants `0..34` and `NAMES` order unchanged (`rule_slots.rs` accepts exact JSON lengths `18`, `20..N`, rejects `19`, `N+1`; `coding_leaves.rs:63` pins `NAMES[18..20]`; `higher_rank_pricing.rs:70-85` restores `fixtures/legacy18.json` resized to 22 slots).
- `mixed_grid.rs:321` (`only_frontier_grids_compete_for_a_local_slice`) explicitly asserts `probe_with_budget` returns `Run` at `!b.frontier` on `[4,5,6] cap=12, b.nodes=14_000`.
- `crates/sudriter-cli/tests/proof_exhausted.rs:55-58` asserts `MM 2x3x5 rank --no-flips --warmup-secs 0 --threads 2 --time-limit 30` exits `<15s` with `UNKNOWN / ProofExhausted / cap=29 / spool <= 5 samples`.
- `crates/sudriter-cli/src/resume.rs:169` special-cases `key == "shared_bound"` in streaming header size validation (`JSON_LIMIT` vs `HEADER_BYTES + BUFFER`) — add `lower_cert` there too.
- `debug_samples.rs`, `orbit_propagate.rs`, `revalidation.rs` assert checkpoint isolation; `live.rs:673-679` checks `root_pass` omission; `metrics.rs:245-260` checks `filter_reason` prefixes; `tests/orbit_transport.rs` and `restricted_rq.rs` check `b.frontier` skips.
