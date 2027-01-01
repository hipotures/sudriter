# A direct lower bound of 26 for SS4 over the binary field

**Theorem.** The tensor $T$ of the map $(S,W)\mapsto SW$ on two symmetric $4\times4$ matrices over $\mathbb F_2$ has rank at least **26**. The two verified 32-term models therefore give

$$
\boxed{26\le R_{\mathbb F_2}(T)\le 32.}
$$

The proof rules out a 25-term decomposition at the root. An encoding of the proof needs only a rule identifier if the checker recomputes the finite data from the input. This document and the Rust checks are research artifacts. The production checker at revision `0d5ac29` has no such rule.

The [shallow-rules report](agent2-shallow-rules/report.md) derives the puncturing proof and gives a standalone checker. Here a second implementation constructs the spaces explicitly and tightens one incidence count. Both implementations work from basis products. Neither uses a prior lower bound, a branch search, or an automorphism assumption.

## 1. From a decomposition to a binary code

Use the ten upper-triangular entries of each input in row-major order. Off-diagonal basis matrices have both symmetric entries set. Number the output bits from zero in row-major order. Let $M_h$ denote the $10\times10$ contraction on an output mask $h$.

Suppose that $T=\sum_{i=1}^{25}a_i\otimes b_i\otimes c_i$, padding a shorter expression with zero terms. Then $w(h)=(\langle h,c_i\rangle)_i$ satisfies

$$
 M_h=\sum_{i:w(h)_i=1}a_i b_i^t,\qquad |w(h)|\ge\operatorname{rank}M_h .
$$

Multiplying all 100 basis pairs and applying binary elimination to all 65,535 nonzero masks gives the following counts. Ranks zero through three do not occur.

| Rank | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Masks | 226 | 0 | 4,145 | 6,160 | 24,892 | 20,320 | 9,792 |

Thus $w$ is injective. Its image has dimension 16 and distance at least four. Every word of weight four **or five** corresponds to a rank-four contraction. Write $W_4,W_5$ for their counts.

## 2. Why each input support can account for very few words

For nonzero four-bit vectors define $x(u,v)(S)=u^tSv$. Let $U_u=\{x(u,v):v\in\mathbb F_2^4\}$ on A, and define $V_v$ on B in the same way. Each has dimension four. For the mask $h=uv^t$ the contraction is $(Su)^t(Wv)$, with column and row spaces $U_u,V_v$. The remaining rank-four mask is the identity matrix. Its contraction is the dot product of the diagonals because the two occurrences of every off-diagonal entry cancel. It gives the diagonal support on each side.

The verifier checks these 225 distinct outer products and the identity. For every one of the 15 regular spaces $U_u$ it also checks the following facts, and repeats them on B.

* Projecting A modulo $U_u$ kills precisely the four-dimensional mask space $K_u=\{uv^t:v\in\mathbb F_2^4\}$. Every mask outside the kernel has projected contraction rank at least three.
* In every hyperplane of $K_u$, the span of all row spaces has dimension nine. This is checked on all 15 hyperplanes for each $u$.
* For distinct nonzero masks in $K_u$, their row spaces intersect in dimension one.

Fix $U=U_u$ and let $m$ positions have $a_i$ outside $U$. The projected tensor has output support dimension $16-4=12$. Restrict masks to any linear complement of the kernel. A length-16 decomposition would give a binary dimension-12 code of distance at least three. Disjoint radius-one balls would use $2^{12}\cdot17>2^{16}$ points. The projected rank is at least 17.

In particular, the projected products $\bar a_i b_i^t$ at those $m$ positions span a space of dimension at least 17. Otherwise choose a basis from the products themselves and collect the output coefficients on that basis to obtain a shorter decomposition. Thus $m\ge17$, so at most eight positions are inside $U$.

If seven or eight were inside, $m\le18$ and the space of relations among the outside products would have dimension at most one. For each mask in $K_u$ the outside coordinates of $w(h)$ give such a relation. This linear restriction map therefore vanishes on a subspace of dimension at least three inside $K_u$. On a hyperplane of that kernel space the contractions use only inside positions. Their combined row space has dimension at most eight, contradicting nine. **At most six positions are inside any regular support**, on either side.

## 3. Count the words of weights four and five

Say a word uses its A support when all active A factors lie in the column space of its contraction. Define use on B analogously.

* For a weight-four word the four active factors on each side must be a basis of that side's support. It uses both supports.
* A weight-five word uses at least one support. If both families of five factors were independent, their matrix product would have rank five. A dependent family spans a space of dimension at most four, which must equal the corresponding rank-four support.

A regular support can be used by at most one such word. Two weight-four words using it could share at most one position, since their opposite supports intersect in dimension one and their opposite factors are independent within each word. Their union would have size at least seven. If either word weighs five, the binary distance bound gives union size at least $\lceil(4+5+4)/2\rceil=7$. Either case contradicts the six-position limit.

The diagonal support occurs for only one mask. With 16 supports on each side we have $2W_4+W_5\le32$.

On A, direct enumeration of all 1,023 nonzero vectors shows that 120 belong to exactly two supports and 903 belong to none, **including the diagonal support in the count**. A zero factor cannot occur in a word of weight four. Since every support accounts for at most one weight-four word, $4W_4\le2\cdot25$, hence $W_4\le12$. Counting the diagonal mask separately gives the weaker $W_4\le13$ in the independent checker. Both bounds suffice.

## 4. Delete each coordinate once

Delete one coordinate from every word. This operation, called puncturing, preserves dimension 16 and leaves distance at least three. In length 24 the $1+24+\binom{24}2=301$ error vectors of weight at most two occupy at most $2^{24-16}=256$ cosets. A coset containing $t>0$ errors supplies $\binom t2\ge t-1$ unordered collisions, so there are at least 45.

Two different errors in the same coset sum to a word of weight three or four. Each such word accounts for exactly three unordered pairs, by the three partitions into a singleton and a pair, or into two pairs. Across all 25 punctures an original weight-four word remains short every time. A weight-five word becomes short in exactly its five active coordinates. No other word contributes. We obtain

$$
\begin{aligned}
 1125=25\cdot45
 &\le 3(25W_4+5W_5)\\
 &=45W_4+15(2W_4+W_5)\\
 &\le45\cdot12+15\cdot32=1020 .
\end{aligned}
$$

This contradiction proves the theorem. Even the separate-diagonal estimate gives only 1,065 collisions. The argument does not exclude length 26.

## 5. Reproduction

For a single-file review, [ss4_26.rs](checks/ss4_26.rs) contains the explicit-support checks and both length-32 models. It needs no external data. See [the verified output](checks/standalone.txt) and [build instructions](README.md).

The two direct checks use Rust's standard library. The wrapper publishes each run to the configured Visualis source on Linux. Run from the repository root.

```sh
cd research/ss4-swarm
rustc --edition 2024 -O publish.rs -o publish
cd agent2-shallow-rules
rustc --edition 2021 -O -C overflow-checks=yes puncture.rs -o puncture
../publish shallow 'Recompute the grouped-support proof of 26' ./puncture
cd ../checks
rustc --edition 2024 -O -C overflow-checks=yes verify_cover.rs -o verify_cover
../publish checks 'Recompute the explicit-support proof of 26' ./verify_cover --direct
../publish checks 'Verify the small BFS tables and the separate cover proof' ./verify_cover
../publish checks 'Verify the output-line lower bounds' ./verify_cover --output
```

* [Grouped supports](agent2-shallow-rules/puncture.rs) and [output](agent2-shallow-rules/puncture.txt) give the 1,065 bound. [Lean arithmetic](agent2-shallow-rules/Collision.lean) checks conditional numerical deductions. The geometric reasoning and finite enumeration are outside Lean.
* [Explicit supports](checks/direct26.rs), [common tensor and rank routines](checks/verify_cover.rs) and [output](checks/direct26.txt) give the 1,020 bound. On each axis the checker verifies 15 projections, 1,575 intersections and 225 hyperplanes.
* [Small checks](checks/verification.txt) use eight complete BFS tables with 864,512 tensors in all. Many shapes cannot meet the rank-four hypothesis. A further $4\times4\times2$ example has three rank-four contractions. A six-term construction and a bidirectional BFS with 675 generators and 161,326 states per radius-two ball prove exact rank six. The puncture test excludes caps four and five and allows equality at six. No false cuts were found. These tests exercise the counting logic. The specialised support facts are checked on SS4 itself.
* The [separate mixed-distance proof](SS4-25-proof-v1.md) yields 25 via a single cover. [Every output-line quotient has rank at least 24](checks/output-quotients.md) by restricting input-quotient spectra. [A different proof](agent3-lifting-31/lower.md) counts triples of parity-check columns.

## Engineering recommendation

First implement a deterministic root check of the rank-four groups, their quotient kernels, the hyperplane supports and the two word-count inequalities. The input tensor and the cap determine every check. A checker should reject when a hypothesis fails or a resource bound is exceeded. A search rule can invoke it before generating any cover. The current proof does not need DAG storage, transport witnesses or a running search. It does not settle any of caps 26 through 31.
