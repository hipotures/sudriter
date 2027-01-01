# A computational proof that the binary symmetric 4 by 4 product needs at least 25 terms

**Result.** For the tensor of the map $(S,W)\mapsto SW$ on two symmetric $4\times4$ matrices over $\mathbb F_2$, the rank is at least **25**. This proof alone gives **[25, 32]**. The [direct puncturing proof](SS4-26-proof-v1.md) improves the lower bound to 26. Neither proof assumes that a known decomposition is optimal.

This is a finite computation with a standalone Rust verifier. It uses no numerical optimisation, symmetry assumption, search log or production solver. It does not produce an SDT file accepted by the checker at revision `0d5ac29`.

## One cover suffices

Use the ten upper-triangular entries in row-major order, starting at bit zero. An off-diagonal basis element has a one at both symmetric positions. The 16 output entries are row-major. The verifier multiplies each of the 100 basis pairs over the binary field.

Suppose the following decomposition uses at most 24 terms.

$$
  T=\sum_i a_i\otimes b_i\otimes c_i .
$$

Contract A by the mask $h=40$. The resulting matrix has rank 10, so some factor $x=a_i$ has $\langle h,x\rangle=1$. Quotienting A by the line spanned by $x$ kills this term. Hence **one of 512 specified quotients must have rank at most 23**.

For each of those directions, the verifier uses pivot $p=\min\operatorname{supp}x$ and sends each A vector $a$ to $a+a_p x$. This map has kernel $\langle x\rangle$ and its pivot coordinate is zero. Retaining that zero in memory changes no rank. The example $x=2$ is *outside* this particular cover. It is checked separately. No orbit identifications are required.

## Why a 23-term decomposition forces 171 collisions

For any of these quotients $Q$, pad a purported decomposition to 23 positions with zero terms. Let $M_u$ be the matrix obtained by contracting C with $u$. The activation vector

$$
 w(u)=(\langle u,c_i\rangle)_{i=1}^{23}
$$

has weight at least $\operatorname{rank} M_u$. The scan checks all 65,535 nonzero masks per quotient and finds minimum rank at least three. Thus the image is a binary **[23,16]** linear code of distance at least three.

The 23 singleton errors and 253 two-position errors are all outside the code. Their 276 syndromes occupy at most $2^7-1=127$ nonzero classes. The smallest possible number of unordered pairs of different errors in the same class occurs when the class sizes differ by at most one. Moving an error from a larger class to one smaller by at least two strictly decreases the count. The minimum is

$$
  105\binom{2}{2}+22\binom{3}{2}=171.
$$


Two colliding errors sum to a codeword of weight three or four. A weight-three word has three partitions into a singleton and a pair. A weight-four word has three partitions into two pairs. All such partitions give collisions. Hence the number of collisions is exactly $3(A_3+A_4)$, where $A_i$ counts codewords of weight $i$. We must have **at least 57 short words**.

## Why the tensor permits at most 55

Let $D_j$ be the number of nonzero C masks of contraction rank $j$. Allow all $D_3$ masks to be short, including those whose word might have weight four. Any remaining short word must have weight four and contraction rank four.

Each such tight contraction is a sum of exactly four nonzero rank-one matrices. Their left factors span its column space, and their right factors span its row space. For each nonzero pair $(a,b)$, let $J(a,b)$ be the number of rank-four contractions in whose column and row spaces the two vectors respectively lie. Compute $J=\max J(a,b)$ by enumerating the $15\cdot15$ pairs per contraction. A term with a zero factor contributes no incidence. If $F$ short words have rank-four contractions, then $4F\leq 23J$.

For the 60 difficult quotients, $D_3=30$, $D_4=196$, $J=8$. Form the A subspace

$$
 U=\operatorname{span}\{a:\exists b,\ J(a,b)>4\}.
$$

It has dimension two in every one of these quotients. The verifier projects A further by $U$ and checks that every nonzero C mask still has contraction rank at least three.

Suppose $s$ of the 23 terms have A factor outside $U$. The projected tensor has a decomposition of length at most $s$ and therefore a length-$s$, dimension-16 binary code of distance at least three. Disjoint radius-one balls require $2^{s-16}\ge s+1$, so $s\ge21$. Each of these at least 21 terms contributes at most four incidences. At most two terms can contribute more. Consequently

$$
 4F\le21\cdot4+2\cdot8=100,\qquad
 A_3+A_4\le30+25=55.
$$

There are at most **165 collisions**, contradicting 171. For the other 452 quotients $D_3=0$ and $J\le8$, so even the elementary bound gives at most $3\lfloor23\cdot8/4\rfloor=138$ collisions. This excludes every child and proves the result.

## Fully enumerated evidence

| Directions in the cover | $D_3$ | $D_4$ | $J$ | $\dim U$ | Minimum after projection | Collision upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 72 | 0 | 226 | 4 | 0 | 4 | 69 |
| 20 | 0 | 226 | 6 | 2 | 2 | 102 |
| 240 | 0 | 226 | 8 | 5 | 1 | 138 |
| 120 | 0 | 226 | 8 | 9 | 0 | 138 |
| 60 | 30 | 196 | 8 | 2 | 3 | 165 |

The projected packing argument is optional and is disabled whenever the projected minimum is below three. The first four rows also satisfy the existing PairPacking inequality. All counts above are direct enumerations for the fixed mask, with no sampling.

## Reproduction and safeguards

From `research/ss4-swarm/`, use a Linux machine with Rust and Visualis installed.

```sh
rustc --edition 2024 -O publish.rs -o publish
cd checks
rustc --edition 2024 -O verify_cover.rs -o verify_cover
../publish checks 'Recheck the SS4 rank-25 cover and small BFS tables' ./verify_cover
../publish checks 'Recheck second quotients on A' ./verify_cover A
../publish checks 'Recheck second quotients on B' ./verify_cover B
```

The checker itself uses only the Rust standard library. The wrapper handles Visualis. Compare the output with [the saved run](checks/verification.txt). All verification uses ordinary assertions, including in an optimised build.

The BFS builds exact distances from zero by adding every nonzero rank-one tensor in each shape. The checker tests every tensor in $2\times2\times2$, the three permutations of $2\times2\times3$, the three permutations of $3\times3\times2$, and $4\times4\times1$. These eight spaces contain **864,512 tensors**. The distance-three guard admitted 66,024. Across caps from zero through $ab+1$, 234,360 exclusions gave **zero false cuts**. The additional matrix case contributed 20,160 exclusions beyond basic radius-one packing. These small cases test the implementation and do not by themselves establish the exceptional-subspace argument. The proof above establishes that step.

## Scope of the engineering change

An implementation can keep the current cover and use ordinary PairPacking on 452 children. Add a deterministic C-axis leaf replaying the mixed-distance check on the remaining 60. The checker can recompute the exceptional subspace from the sorted support votes and test its quotient directly. Bound the number of rank-four masks as for PairPacking, reject on overflow, and use integer arithmetic throughout. No matrices or incidence lists need to be accepted from an untrusted file.

The [in-memory replay experiment](checks/replay.rs) used **513 step objects** and measured **1,029 bytes** before the header, compression and transport fields. The stock library confirmed 452 PairPacking leaves and rejected the remaining 60 on the distance test. The experiment used a private two-byte leaf consisting of a placeholder tag and the C axis. The adapter then verified all 512 children, including 60 with the new rule. It rejected truncation, a changed cover, an incorrect axis and the all-PairPacking template. The stock decoder correctly rejects the private tag. No production code was changed and no SDT file was emitted. See [the replay output](checks/replay.txt).

To repeat this optional integration test, start in `checks/` with `CERT_RLIB` pointing to an existing, compatible `libsudriter_cert-*.rlib` from the repository. The test here used `libsudriter_cert-d38fed89de5375a5.rlib`.

```sh
rustc --edition 2024 -O --cfg cert_probe -L dependency="$(dirname "$CERT_RLIB")" \
  --extern sudriter_cert="$CERT_RLIB" verify_cover.rs -o replay
../publish checks 'Recheck the in-memory cover adapter' ./replay --replay
```

The optional [A](checks/depth_A.txt) and [B](checks/depth_B.txt) scans evaluate this specific threshold-four rule on every second quotient below $x=2$. At child cap 22 the best masks leave 48 of 256 A directions and 68 of 512 B directions unresolved. At child cap 23, relevant to a root cap of 25, the minima are 256 and 416. The successful depth-one argument does not automatically give rank 26.
