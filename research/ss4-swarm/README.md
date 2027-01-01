# SS4 over F₂

**The verified interval is [26, 32].** Start with the [direct proof](SS4-26-proof-v1.md) and its [single-file Rust check](checks/ss4_26.rs). The checker rebuilds the 100 symmetric basis products, checks the finite geometric hypotheses, verifies the arithmetic contradiction at 25 and checks both embedded upper-bound witnesses. The counting deductions are in the proof. Only the arithmetic part has a Lean draft.

Run these commands from this directory on a Linux host configured for Visualis. The standalone checker itself has no dependencies beyond Rust.

```sh
rustc --edition 2024 -O publish.rs -o publish
rustc --edition 2024 -O -C overflow-checks=yes checks/ss4_26.rs -o checks/ss4_26
./publish checks 'Verify SS4 rank interval from the primary tensor' checks/ss4_26
```

All calculations refer to the product tensor at revision `0d5ac29`. Each track was developed in isolation. The reports retain their original conclusions. The comparison and extra checks in this directory were completed separately.

| Track | Verified result | Decision |
|---|---|---|
| [Orbit reduction](agent1-orbit-dag/report.md) | Rank at least 25 with 22,346 stored nodes in place of 344,325,633 expanded occurrences. The full logical merger would use 13,356. | GO with the existing terminal rules, better masks and checked symmetry transport. |
| [Local lower bounds](agent2-shallow-rules/report.md) | Rank at least 26 by a direct root test. All 1,023 first A directions exclude 23. All 3,068 labelled second directions below the two difficult types exclude 22. | GO first. The proof at 25 terms needs one root check and no cover. |
| [Lifting at cap 31](agent3-lifting-31/report.md) | The minimum C cover has 14 orbits. All 76,204,800 fibers in the specified two-seed family fail. | NO-GO for extending those flip components or claiming a C proof from current bounds. The global question remains open. |

## How the conclusions fit together

* The three proofs of at least 25 are compatible. The graph solves a narrower engineering question by using only existing terminal rules. A [separate mixed-distance check](SS4-25-proof-v1.md) needs just one cover. The direct puncturing proof for 26 supersedes the proposed cap-25 follow-up in the lifting report.
* On the 25-term root, [the first checker](agent2-shallow-rules/puncture.rs) counts the identity contraction separately and permits at most 1,065 collisions. [The explicit-support check](checks/direct26.rs) includes its diagonal space when bounding the multiplicity of each A factor and permits at most 1,020. Both contradict the same minimum of 1,125.
* The two first-quotient calculations use different valid relaxations. Counting all 277 errors in 128 bins gives a floor of 170. Separating the zero syndrome leaves 276 errors in 127 bins and gives 171. The corresponding bounds of 162 and 165 are both sufficient. The [full per-rule table](agent2-shallow-rules/bounds_by_rule.tsv) shows that the basic mixed rule alone is insufficient on some children.
* The mask 256 at T1 is in the original A coordinates. Deleting the pivot coordinate of mask 2 changes that label to 128. Smallest orbit count and smallest closed proof differ. The successful strategy uses 190 depth-three classes, while the minimum of 96 without a closure constraint leaves open cases. A shape of 8 by 8 by 16 first occurs at depth four.
* The [triple count](agent3-lifting-31/lower.md) and the [restriction proof](checks/output-quotients.md) both give 24 as a lower bound for every output-line quotient. For representatives 1, 2 and 18 the upper bound is 31. For the other 30 it is 32. Exact quotient ranks and the parent caps 26 through 31 are unresolved.

## Next engineering step

Implement the [direct test](SS4-26-proof-v1.md) in the certificate checker, then expose it to search. Recompute the rank-four groups, projection kernels, hyperplane ranks, incidence bounds and puncture count from the tensor. Reject unsupported cases and add negative controls. General DAG support can wait for a problem that needs it. At cap 31 the most informative constructive target is a 30-term witness on the C quotient by representative 1 outside the closed flip graphs. Its orbit spans C, so success would also block every proof relying only on a spanning C cover. A failed search would be inconclusive.

## Reproducibility

The reports give exact inputs, launch commands, scope and limitations. The orbit and lifting harnesses use the existing checkout for some checks. The two self-contained proof sources [ss4_26.rs](checks/ss4_26.rs) and [ss4_rank25.rs](agent1-orbit-dag/ss4_rank25.rs) work independently of that checkout. To regenerate the former in the original repository, use `bash checks/package.sh`. Local experiments, including small regressions, used the [Visualis wrapper](publish.rs). It validates the definition and both status records and publishes the summary plus elapsed time to the configured source. Some data files describe budgeted solver calls and samples. Those timings and closure rates need not reproduce exactly. The final proof replays are deterministic.
