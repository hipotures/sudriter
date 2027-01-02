# Restriction graph lemmas

Mathematical excerpt from the supplied ASTRA_MM333_22_REPORT.md, Sections 1–2. The current benchmark is in ASTRA_CHAR2_GROWTH_REPORT.md.

## 1. Why the root closes

Write the arbitrary binary tensor as \(T=\sum_{i=1}^{s} x_i\otimes b_i\otimes c_i\), omitting zero terms. Its contraction at \(y\) is the binary matrix \(T_y=\sum_i x_i(y)b_ic_i^t\). Let \(L(S)\) be a proved lower bound on the restriction to \(S\) of the first input.

**Capacity theorem.** For any \(E\le S^*\), every decomposition of the restriction satisfies
\[
  \#\{i:x_i\in E\}+L(E^\perp)\le s .
\]
Here labels are in local coordinates and multiplicities count. Restricting to the common kernel removes precisely those terms. This proves the inequality even if the remaining list can be shortened.

**Split theorem.** Place the first coordinate in any bijective rectangular grid \(G\). Put \(P_{(i,u),(j,v)}=T_{G_{ij},u,v}\) and \(w(x)=\operatorname{rk} [x_{G_{ij}}]\). A simple term contributes a Kronecker product of that label matrix with \(bc^t\), of rank at most \(w(x)\). Hence \(\operatorname{rk}P\le\sum_i w(x_i)\). At cap \(r\), take at most \(r\) largest weights from the multiset with \(\max(0,r-L(\ker x))\) copies of each nonzero \(x\). Their sum bounds the possible split rank from above.

The input uses row-major matrices, output bit 0 first. Its checked split is a \(27\times27\) matrix of rank 27. The graph gives the following complete enumeration of all 511 nonzero labels.

| Weight | Number | Hyperplane node | Proved \(L\) | Maximum copies at 21 | Maximum copies at 22 |
|---:|---:|---:|---:|---:|---:|
| 1 | 49 | 1 | 20 | 1 | 2 |
| 2 | 294 | 2 | 21 | 0 | 1 |
| 3 | 168 | 3 | 21 | 0 | 1 |

A list of length at most 21 would have split weight at most 21. Since \(27>21\), this excludes **every** such list. No symmetry, distinctness or proximity to a known algorithm is imposed on the sought decomposition. The split alone does not close cap 22.

## 2. Deriving the table from entries

**Restriction graph.** Start at the identity basis. At a node with basis \(S\) of size \(d\), require one checked edge for every nonzero \(d\)-bit local label. Verify the proposed invertible maps on every basis slice, allowing interchange of equal-size remaining modes. Each map satisfies \(M(Gy)X=Y M(y)\) or its transposed version, with slices viewed as maps. Compose verified actions only. For each edge check that the transported local hyperplane and transported child have equal reduced spans. Compute the pullback of further labels by changing basis. Every lookup descends strictly in dimension. Induction therefore validates every capacity used by a parent, regardless of whether the group is maximal.

The two action lists have lengths 168 and 336. The graph has 496 representatives and 15,311 edges. The replay starts from zero and checks each proposed target in increasing dimension. It reuses the supplied graph proposal. It consumes no previous table as an axiom.

**Elementary rules.** Use the three flattening ranks and child monotonicity. A child may also lose \(e\) support dimensions on a different mode. Choose \(e\) parent term factors independent modulo that child's support and quotient by their span. This deletes at least \(e\) terms while acting injectively on the child support. Restricting the first axis then proves \(R_{\rm parent}\ge L_{\rm child}+e\). Take the larger of the two losses. At any proposed length \(r\), if
\[
 \sum_{x(y)=1}\max(0,r-L(\ker x)) < \operatorname{rk}T_y
\]
for a contraction \(y\), even all possible active terms cannot supply its rank.

**Square-zero pencil rule.** Normalize an invertible component to \(I_n\) and call the other matrix \(X\). If \(X^2=0\), then \(r\ge n+\operatorname{rk}X\). Choose \(n\) terms active in \(I\) with independent left factors and change basis by similarity to make them coordinate vectors. Let \(D\) be their diagonal of coefficients in \(X\). In \(F=X-DI\) these \(n\) terms cancel and each other term contributes rank at most one. For \(J=\operatorname{im} X\subseteq\ker X\), \(DJ\subseteq\operatorname{im}F\cap\operatorname{im}D\) and \((I-D)J=(I-D)\operatorname{im}F\). The two right-hand dimensions sum to \(\operatorname{rk}F\), since \(D^2=D\). This proves the rule. It handles the difficult size-nine pencil with normalized square-zero rank three.

**Exhaustion.** Each new trial at \(r\) starts with \(R\ge r\) established. It suffices to rule out exactly \(r\) terms. The checker enumerates bounded multiplicity vectors. At larger nodes it expands labels to ordered slots and requires the first \(m\) slots for multiplicity \(m\). It checks every retained incidence row from its generating basis. Missing rows can only expand the search. Saturating a capacity drops its later slots. Larger rows are tested on complete candidates.

The search keeps a lexicographically minimal sorted list under verified stabilizers. If the image of a prefix sorts earlier, the corresponding full image starts no later than that earlier prefix. This contradicts minimality. Slot permutations must preserve the copy counts and slot order. Testing only some actions or only early depths is safe. For parallel traversal a deterministic function of the selected prefix assigns a subtree to one worker. All shard indices must pass.

**Residual theorem.** At each nonzero contraction maintain its residual matrix \(M\) and remaining activity \(n\). Reject if \(\operatorname{rk}M>n\). If equality holds, deleting an active pair \(bc^t\) must lower rank. Equivalently \(b\in\operatorname{col}M,\ c\in\operatorname{row}M,\ c^tz=1\) for any solution \(Mz=b\). Reduce to the invertible rank block to see the last condition. If \(\operatorname{rk}M=n-1\), two outside factors would raise rank, so \(b\) lies in the column space or \(c\) in the row space. Intersect these constraints, solve the remaining affine equations exactly, XOR each update at every affected contraction and recurse. At zero remaining terms all contractions must vanish.

**Repeated labels.** In a shortest list the \(p\) pairs sharing one label have independent second factors and independent third factors. Otherwise their matrix sum has rank below \(p\) and fewer terms suffice. A change of basis within this block can make any nonzero combination of second factors the first one, compensating by the inverse transpose on third factors. If the admissible second space from tight contractions has dimension \(m\), its first \(m-p+1\) basis vectors span a space meeting that \(p\)-space nontrivially. With this choice fixed, adding combinations of the other \(p-1\) third factors is still possible, with compensating changes of the second factors. Thus the affine space for the first third factor must have dimension at least \(p-1\). These arguments also apply after a partial assignment that extends to a shortest list.

At the first deletion, verified actions fixing the first mode reduce joint pairs to local minima. There are 168 such actions and 2,079 pairs retained. For a repeated block some nonzero second vector has its top \(p-1\) bits zero. Minimization in second-then-third order preserves that bound. The implementation uses joint bit masks at the first deletion, then dynamic elimination. Rank, parity and coverage are integral throughout.

