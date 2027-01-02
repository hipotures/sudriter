# ASTRA Round 4C · Binary tensor upper bounds

**GO for MM237 at exactly 35 and MM335 at most 36.** Both beat the starting estimates in the brief. Both upper bounds were already present in prior work. This run independently recovered them with CUDA, built a second route to 35 from smaller blocks, and replayed the MM237 lower certificate.

**NO-GO for a new rank record.** SS4 at 31, its output quotient at 30, MM344 at 37, MM444 at 46 and the additional MM335 target of 35 remain unresolved here. The search did leave closed components. The most useful results are a reliable block constructor, a 47-term global change for MM444 and a precise obstruction to local changes on SS4 and its quotient.

## Verified outcomes

Every witness is a JSON list of unsigned binary mask triples. Matrix coordinates use row-major order. SS4 inputs use the ten independent upper-triangular entries, including the diagonal. Q1 means SS4 modulo the line through $E_{00}$, with the low bit removed from each output. Times are wall times in seconds. Fixed-budget CUDA timings describe the complete invocation, including startup, and cannot be read as first-hit times.

| Tensor | Requested | Verified here | Bits | Witness and timing |
|---|---:|---:|---:|---|
| [MM237](inputs/MM237.json) | 35 | **EXACT 35** | 1,764 | [Learned blocks](witnesses/MM237-35-learned.json), 0.454 ms from cached factors. Fresh benchmark median 0.583 s. [Direct CUDA](witnesses/MM237-35-CUDA.json), 3.293 s |
| [MM335](inputs/MM335.json) | ≤37 | **≤36** | 2,025 | [Cold CUDA](witnesses/MM335-36-CUDA.json), 4.250 s. [Another CUDA run](witnesses/MM335-36-CUDA2.json) and [prior control](witnesses/MM335-36-AT.json) |
| [SS4](inputs/SS4.json) | ≤31 | ≤32 | 1,600 | [Cold CUDA](witnesses/SS4-32-CUDA.json), 4.240 s |
| [Q1](inputs/Q1.json) | ≤30 | ≤31 | 1,500 | [Outside the two projected families](witnesses/Q1-31-outside.json), 4.286 s. [Projected control](witnesses/Q1-31-projected.json) |
| [MM344](inputs/MM344.json) | ≤37 | ≤38 | 2,304 | [Cold CUDA](witnesses/MM344-38-CUDA.json), 4.253 s |
| [MM444](inputs/MM444.json) | ≤46 | ≤47 | 4,096 | [Original control](witnesses/MM444-47-global00.json) and [one global exchange](witnesses/MM444-47-global01.json). Cold CUDA reached 49 in 4.263 s |

**Exactness for MM237.** Sudriter excluded cap 34 using `MovingProducts` in 0.0189 s. Its [136-byte compressed certificate](certs/MM237-cap34.sdt.zst) returned `OK` in 0.0016 s. A seeded rank run returned `EXACT 35` in 0.0480 s. These are separate process timings from [the native output](results/exact.json). The rank run used the [4+3 construction](witnesses/MM237-35-blocks43.json). The table also provides the independently learned 3+4 construction. No other row is claimed exact.

**Why these are recoveries.** The earlier ASTRA Moving Gen archive already contains a 3+4 composition and an AlphaTensor 36-term MM335 witness. The [Lille catalogue](https://fmm.univ-lille.fr/index.html) lists both product counts. This run did not use a 35-term template to learn the smaller factors. The two unseeded MM335 witnesses and the prior control have [different factor-matrix rank histograms](results/classify.json), an invariant under the usual matrix basis changes and slot symmetries.

## What to integrate in Sudriter

### 1. GO for verified block composition at initialization

Split the right input into its first three and last four columns, $B=[B_3\ B_4]$. The two subproblems share the left input and have disjoint output columns, so $AB=[AB_3\ AB_4]$ uses $15+20=35$ terms. [construct.py](construct.py) embeds the right and output masks by row and column offset. The stored learned factors came from separate four-second warmup runs of [4.284 s](results/MM233-learned.json) and [4.249 s](results/MM234-learned.json). The paired timings below use fresh factors with warmup disabled.

The strongest measured improvement in hitting a target was **12/12 versus 5/12** for MM237. Each paired trial alternated the order of the strategies within its batch. Direct `solve` got a two-second limit. The other strategy started two fresh CUDA solves for MM233 at 15 and MM234 at 20, each with a two-second limit, composed the checked results and passed the assembly to a no-flip cap-35 solve. All twelve complete block attempts took under 0.630 s. Thus the larger nominal aggregate budget was never needed. The median of direct wall times including seven timeouts was 2.257 s. Among the five direct successes it was 0.533 s. The advantage was consistency. The block median of 0.583 s sums both solver process times, assembly, JSON save and the parent check. It excludes Python harness overhead between calls. [Paired data](results/summary.json) and [driver](speed.py).

[blocks.py](blocks.py) uses the raw tensor. For an output covector $g$, contract to an A by B matrix. A rank-three contraction identifies a kernel in A. The annihilator of all outputs from that kernel recovers the seven-dimensional column space of covectors. Evaluating a complement to the kernel against this space gives the middle basis. Dual evaluations then give the left and output bases. A small dynamic program partitions the width using the shortest available witnesses, and the constructor transports the result back to the original coordinates.

In [100 dense independent changes of basis](results/blocks.json), all recompositions reproduced the raw tensor. Cached template recognition, assembly and reconstruction took a median 0.879 ms, with a maximum of 2.197 ms. Two dense examples are included in [the audit](results/verified.json). This prototype assumes the displayed orientation, searches a bounded set of covectors and has a small template bank. In Rust, try the six orientations under a short budget in `seeds::portfolio`, cache only verified blocks, and fall through on a failed reconstruction. No generator-name dispatch is required.

### 2. GO for a cheap global exchange on isolated anchors

For the [MM444 binary seed](seeds/MM444.json), let $P_i=a_i b_i^t$. The XOR of all 47 products is itself a rank-one matrix $P_*=xy^t$, with row-major factor masks $x=8519$ and $y=917$. For any pivot $i$,
$$
T=P_*\otimes c_i+\sum_{j\ne i}P_j\otimes(c_j+c_i).
$$
All 47 resulting lists change **every triple** and have no ordinary equal-factor flip. Including the original, the 48 distinct, independently verified lists have five different matrix-rank profiles with counts 4, 4, 4, 12 and 24. This proves at least five inequivalent profiles under the usual matrix basis changes and slot permutations. No claim is made that any profile is new to the literature.

The standalone [Rust implementation](escape.rs) tests all three orientations. The [replay benchmark](results/rust.json) generated all 47 alternatives in a median **4.64 µs** on this host. A miss on SS4 cost 0.113 µs. Both times exclude full tensor verification. The Rust output matched all Python candidates and passed 1,000 additional randomized input cases. Run it on newly isolated anchors, deduplicate results by profile, then verify before GPU migration.

**Limit.** At one exemplar of each profile, full rank-one enumeration in all three pair spaces returned only members of this 48-state set. Four five-second CUDA reseeds stayed at 47. [Tomar's local-optimality study](https://hexagonmath.org/pdf/2611.00375v3) proves depth-18 local optimality for five classes including AlphaTensor. Accordingly, the direct MM444 windows here used 19–24 terms. I did not identify these profiles with the five published representatives by an explicit isomorphism.

### 3. GO for component checks before spending more SAT time

For both supplied SS4 seeds, projection along every conjugate of $E_{00}$ and ordinary flips give only one repeated-factor pattern at length 31. The cold Q1 witness has a different pattern. Its **135,184-state** component is closed and its least lift cost is two terms. The projected control has 27 states and costs one term to lift. Neither can supply a 31-term SS4 lift in its current product span.

The [local proof and replay details](SPAN_AUDIT.md) go further. For the SS4 reference, its projected Q1 control and the outside Q1 witness, every equal-or-shorter decomposition with a different input-product span needs **at least three independent directions outside the old span**. This follows from full enumeration of binary rank-one residues and joint hyperplane tests. It is local to these spans. It does not exclude other 30-term quotients or require a walk to increase its term count by three.

Use this as a host-side filter on selected stagnant anchors. Count verified changes of span and component, since a large term difference alone can overstate progress.

## Experiments that did not lower a bound

**CUDA and Nodus.** The [48 rank runs](results/summary.json) on an RTX 4090 made 184,289,678,898 GPU flips in 158.55 s of summed process time, including residual runs. These figures exclude the separate paired solves. Cold four-second throughput was 1.34–1.58 Gflips/s on Q1, SS4, MM237, MM335 and MM344. The isolated MM444 seed produced only 0.186 Gflips/s. The final native SAT-LNS summaries available in 28 runs reported 79 rewrites and zero landed reductions.

**Larger windows.** [The completed panel](results/astra-r4c-b1abc6f26e6d-windows.json) used six size choices per target, 13–18 except MM444, and eight arms on the same 36 windows. Selection favors low factor-span dimension. Gaussian elimination on fixed leading labels shortens the XOR equations. The Nodus limit was 180 ms per query, one thread per query, up to 11 concurrent queries. The following counts are solver responses on the stated templates.

| Window arm | SAT | UNSAT | Unknown | Median clauses |
|---|---:|---:|---:|---:|
| Unfixed reduction | 0 | 0 | 36 | 83,840 |
| Drop one leading factor, fix others | 0 | 33 | 3 | 10,313 |
| Free two additional factors | 0 | 25 | 11 | 18,748 |
| Same-size rewrite with an excluded triple | 14 | 16 | 6 | 11,712 |
| Overlap-guided +1 then repair | 6 | 23 | 7 | 11,402 |
| Random +1 then repair | 2 | 30 | 4 | 11,712 |
| Overlap-guided +2 then repair | 2 | 28 | 6 | 11,354 |
| Random +2 then repair | 0 | 32 | 4 | 12,392 |

The plus arms used the expanded list to choose factor labels, then re-solved at the original size while forbidding an old triple. All 24 SAT outputs passed reconstruction and Sudriter. [All 24 remained in their input components](results/classify.json). Restricted UNSAT responses cannot exclude a free reduction. **NO-GO for raising the production window cap alone.**

**Four-product bridges.** [bridge.cpp](bridge.cpp) takes four products, shifts their outputs by a pivot output, removes that pivot and refactors the sum using an invertible binary 4 by 4 matrix and its dual. This costs three terms. The comparison used 8,000 trajectories per arm per tensor, up to 4,000 steps each. With no guard, the four-product move reached a state at most one term above the original with at least three new directions in 259/8,000 cold Q1 trials versus 125/8,000 for three ordinary plus moves. On SS4 the counts were 39 versus 5. The guard rejected moves dropping below three directions for the first two thirds of the walk. It raised the Q1 count to 321 but increased measured walk time from 0.0417 to 0.423 s. Across all four arms, [all ten equal-length SS4 departures](results/panel-SS4.json) were GL or transpose images of the original component. [None on Q1](results/panel-Q1.json) returned to 31 with three new directions. No production recommendation for the guard.

**Symmetry and alternative starts.** Direct cyclic and permutation templates at 31 on SS4 and 30 on Q1 gave 12 restricted UNSAT and 12 unknown. I also constructed 112 SS4 and 448 Q1 row interpolation splits. At residual size 15, 384 permutation templates gave 240 restricted UNSAT and 144 unknown. Another 32 cyclic templates timed out. The positive SS4 control reconstructed a 16-term residual with two orbit representatives pinned. Ten GPU descents on selected residuals reached best totals of 32 for SS4 and 34 for Q1. The [20 cyclic and reflection layouts for MM444](results/cyclic.json) at 46 gave two restricted UNSAT and 18 unknown. [17,280 cyclic restrictions](results/flags.json) of the 48 MM444 schemes to MM344 reached 39 after pair merges. CUDA reached 38 from four of five selected restrictions.

## Verification and reproduction

[Final audit](results/verified.json) covered **129 witness files**, 122 distinct file hashes, 342,951 coefficient comparisons and zero mismatches. [audit.py](audit.py) checks dimensions, nonzero masks, exact counts, duplicates and every raw bit independently. Each file also went through `sudriter solve --no-flips --seed` at its own length with a matching re-emitted list. The separate `verify` command checks lower certificates. All four malformed controls were rejected. A timeout supplies no lower bound.

Unpack `ASTRA_UPPER_RECORDS-evidence-v1.zip` in a fresh scratch directory. Check the manifest before replay, since the scripts write new results and measurements.

```bash
export VISUALIS_SPOOL=/tmp/astra_upper_spool
sha256sum --quiet -c MANIFEST.sha256
./replay.sh
```

The script compiles scratch helpers, rechecks witnesses and the certificate, then replays the local census. It does not repeat the CUDA or SAT searches. To repeat one batch of the block comparison, run `./experiment "Repeat MM237 paired block trial" speed.py 4` in the same directory. The replay environment uses Python 3.14, a C++20 compiler with OpenMP, Rust 2024, the installed Visualis validator and the specified local binaries. [runs.tsv](runs.tsv) maps experiment IDs to commands and [logs](logs/) preserves output. The 288-query benchmark supersedes a prematurely terminated 35-response pilot. Five setup and diagnostic failures remain in the archive with their corrected reruns. Nodus subqueries were logged as individual rows in the enclosing experiments. Visualis documents were validated in the requested isolated spool and archived locally in [telemetry](telemetry/). Central ingestion was not checked. The archive closes before its own integrity check finishes, so the final packaging log and telemetry stay in the working directory.

Sudriter revision `32c19b4fa17f35385f01e8c891a948541a57ccbe`, Nodus `2541d7c363b5608022743290662ab6a8241d5567`. Binary digests are in the audit. No source, build, commit or push was made in either checkout.

The local seed extract comes from the earlier ASTRA Moving Gen controls, including Sudriter SS4 fixtures and [AlphaTensor](https://www.nature.com/articles/s41586-022-05172-4) binary factors, © 2022 DeepMind Technologies Limited, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The archived upstream data revision was `1949163da3bef7e3eb268a3ac015fd1c2dbfc767`. The output coordinates were transposed and packed into row-major masks. Derived lists apply the stated exchanges, restrictions or basis changes. The row split extends the local ATS row-diagonal construction. The telemetry wrapper adapts the adjacent Round 4B runner.
