# A computer-assisted lower bound of 27 for SS4 over the binary field

**Claim.** Multiplication of two symmetric four by four matrices over
$\mathbb F_2$, with all sixteen entries of their product as output, has
tensor rank at least **27**. This raises the lower bound of 26 used in
the experiments at revision `154ee10`.

The proof combines the mathematical arguments below with two independently
written Rust programs that check the finite premises. Lean verifies the
two-level counting lemma, the binary character inequality and the final
conditional exclusion. The geometric premises and the minimum-price searches
still require the arguments and executable checks below. There is no SDT
leaf for this result. The production solver and its proof registry are
unchanged.

## How to reproduce the checks

Both Rust programs build the tensor directly, take no input and use the
standard library. Run from the repository root.

```sh
set -eu
mkdir -p target/ss4-rank27
export TMPDIR="$PWD/target/ss4-rank27"
src=research/ss4-rank27
rustc --edition 2021 -O -C overflow-checks=yes "$src/certificate.rs" -o "$TMPDIR/cliques"
rustc --edition 2024 -O -C overflow-checks=yes "$src/check.rs" -o "$TMPDIR/residuals"
rustc --edition 2021 -O -C overflow-checks=yes --cfg controls "$src/controls.rs" -o "$TMPDIR/controls"
rustc --edition 2024 -O -C overflow-checks=yes --test "$src/check.rs" -o "$TMPDIR/tests"
"$TMPDIR/cliques"
"$TMPDIR/residuals"
"$TMPDIR/controls"
"$TMPDIR/tests"
(
    cd lean
    lake build
    for module in TwoPass WeightBound
    do
        lake env lean -DautoImplicit=false -DwarningAsError=true "../$src/$module.lean"
    done
)
```

| Computation | [Clique search](certificate.rs) | [Residual search](check.rs) |
|---|---:|---:|
| Integer scale $S$ | $2^{24}$ | $2^{30}$ |
| Total price of the cheapest 40 labels in the projection | 290,432,212 | 18,587,663,990 |
| Budget $17S$ | 285,212,672 | 18,253,611,008 |
| Short words allowed in the projection, out of at least 99 | 96 | 95 |
| Total price of the cheapest 124 rank-six labels at the root | 439,285,854 | 28,114,316,238 |
| Budget $26S$ | 436,207,616 | 27,917,287,424 |
| Final contradiction margin | 53,440 | 53,440 |

[Controls](controls.rs) constructs binary pencils of exact ranks eight
and nine. Each has three nonzero contractions of rank $k$ for $k=5,6$
respectively. Every term contributes to at most two of these contractions,
so the displayed decompositions attain the lower bound $\lceil3k/2\rceil$.
The pricing bound permits three tight labels in both cases, with two and
three observed. The residual search is also tested against direct sums
of rank-one matrices for all 512 binary three by three matrices, with
both zero and nonuniform prices.

## 1. Activation words and supports

Suppose a tensor has a decomposition
$\sum_i y_i\otimes z_i\otimes x_i$ of length at most $r$. Discard zero
products. A mask $h$ on the output defines the word $W_h$ with bits
$h(x_i)$ and the contraction $M_h=\sum_{i\in W_h} y_i z_i^t$. We identify
a word with its set of active positions. Its weight is at least the rank
of $M_h$. Use a linear section complementary to the contraction kernel,
including after each projection. This gives an injective linear map from
an $n$-dimensional mask space into binary words. We can pad the code with
zero coordinates up to length $r$. All factor counts below use real
positions only.

Write $a,b$ for the dimensions of the two active factor spans, $k$ for
the rank of $M_h$, and $w$ for the weight. The column and row supports of
$M_h$ lie inside the respective spans. By Sylvester's rank inequality,

$$
a,b\ge k,\qquad (a-k)+(b-k)\le w-k.
$$

Call a label *tight* when $w=k$, and *fully supported* on one side when
all active factors on that side belong to its matrix support. Tight labels
are fully supported on both sides. A label with $w=k+1$ is fully supported
on at least one side.

## 2. Pricing a tight decomposition twice

Fix the rank $k$ and let $H$ contain all masks of that rank. For a pair
$p=(y,z)$ write $P_p=yz^t$. A mask offers $p$ when $M_h+P_p$ has rank
$k-1$. These are exactly the possible terms in a shortest decomposition
of $M_h$. Necessity follows by removing the term. Sufficiency follows by
decomposing the residual into rank-one matrices.

**First pass.** Fix an actual position $i$ with pair $p$. Let $H_p$ be
the masks offering $p$. For any partner $q$ let $d(p,q)$ count the
$h\in H_p$ for which $M_h+P_p+P_q$ has rank $k-2$. Give such a partner
price $\lfloor S/d(p,q)\rfloor$. For each $h\in H_p$ compute the minimum
total price of a shortest decomposition of $M_h+P_p$.

Every tight mask through $i$ pays at least this minimum using its other
positions. A particular other position with pair $q$ contributes to at most
$d(p,q)$ of these masks, so its total charge is at most $S$. The longest
prefix of sorted minima affordable with $(r-1)S$ thus gives a cap $D(p)$
on the number of tight labels through $i$. We may always use $|H_p|$
instead. The checks do this for $|H_p|\le3$ at rank four and
$|H_p|\le20$ at rank six.

**Second pass.** Assign $p$ the price $\lfloor S/D(p)\rfloor$ and compute
the minimum cost of a shortest decomposition of each $M_h$. Now every
position pays at most $S$ over all tight masks. Use budget $rS$ to bound
their total number. Both arguments count indices, so they also apply when
several positions have equal factors. Only offered pairs need prices.
A zero first-pass cap would rule out that pair in any tight word. All
offered pairs in these checks have positive caps.

For either pass, if the first unaffordable label has cost $c$ after $f$
affordable labels with costs taken from a list $b_h$, the strict check is

$$
\mathrm{budget}+\sum_h \max(0,c-b_h)<(f+1)c.
$$

Every selection of $f+1$ labels would violate this inequality. The
residual program checks it directly. [TwoPass.lean](TwoPass.lean) proves
both counting steps for arbitrary finite label and position sets in
`Sudriter.TwoPass.twoPass`. Its inputs include the offer containment and
the two lower bounds for the costs of actual bases.

### Checking the minima

The clique program factors $M=YZ^t$ with independent columns on both
sides. In the corresponding coordinates each offered pair $(Ya,Zb)$ has
$a^tb=1$. Distinct pairs in the same basis satisfy $a^tb'=a'^tb=0$.
Indeed the two coordinate matrices of a shortest decomposition obey
$AB^t=I$, equivalently $B^tA=I$. Conversely any such clique of size $k$
gives a decomposition. There are $(2^k-1)2^{k-1}$ individual choices.
The search intersects the remaining suffix in price order with the
compatible neighbors of each selected pair.

The residual program instead enumerates all nonzero pairs in the two
supports, tests rank drops by elimination, and recurses on the actual
residual. Every subset of a shortest decomposition leaves a residual of
rank precisely the number of terms still needed, by subadditivity in both
directions. Consequently each remaining member is eligible at every
earlier step. A shortest decomposition has distinct terms and appears in
sorted order. Both searches prune only when there are too few candidates
or a lower bound from the cheapest remaining prices reaches the incumbent.

For the root, linear substitutions are checked for invertibility and on
every coordinate contraction. They transport offered pairs, residuals,
incidences and prices bijectively. The first program uses twelve
transvections and checks all 4,145 outer minima. The second uses a
transvection and two coordinate permutations and checks seven outer
orbits. Both obtain 34 first-pass orbits above the rank-six threshold.
The projection uses no symmetry reduction in pricing.

## 3. A projection of rank at least 18

Use upper triangular row order for both symmetric inputs and row order
for the output. The nonzero root masks have the following census.

| Contraction rank | 1–3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 0 | 226 | 0 | 4,145 | 6,160 | 24,892 | 20,320 | 9,792 |

Group the rank-four masks by left support. There are fifteen groups of
fifteen and one singleton. Each regular group together with zero is a
linear space of dimension four. In each group the least dimension of
the combined opposite supports over subspaces of dimension $d=0,\ldots,4$
is $R_d$ with

$$ R=(0,4,7,9,10). $$

The checks enumerate these subspaces or independent generators. Every
nonzero factor belongs to at most two supports including the singleton.
The fifteen regular supports lie in a single verified orbit. Transposing
the product exchanges the two inputs and gives the same conclusions on
the right.

Fix the regular support $U$ spanned by the first four coordinate vectors
on the left. Project the first factor modulo $U$ to get $P$. The effective
dimensions are $6,10,12$. On a linear section of the output the contraction
counts in ranks $3,4,5,6$ are $106,175,1582,2232$ respectively.

Assume $P$ has length at most 17. Its code of dimension 12 and distance
at least three has 32 cosets. The 154 errors of weights zero through two
give at least $32\binom42+26\cdot4=296$ unordered pairs in common cosets,
by balancing the bin sizes. A nonzero difference has weight three or
four and gives exactly three pairs, by splitting its support into sizes
one and two or two and two. Thus at least **99** words have weight three
or four. Pricing bounds the contribution from tight rank-four labels by
**39**. We now bound the rank-three labels fully supported on either side.

### Support counts for rank three

Group the rank-three masks of $P$ by equal support on one side. Each
regular group with zero adjoined forms a subspace. The fully supported
labels together with zero form a subspace of it, since they are exactly
the kernel of word restriction to positions outside the support. For a
subspace of dimension $d$, the number of nonzero labels is $2^d-1$ and
the number $t$ of positions in the support must be at least the combined
opposite support dimension. Projecting out the support uses at most
$17-t$ terms. The finite profiles are

| Side | Groups | Labels per group | Minimum opposite dimensions starting at $d=0$ | Projected output dimension | Minimum rank | Bound on $t$ |
|---|---:|---:|---|---:|---:|---:|
| Left | 7 | 15 | 0, 3, 5, 6, 9 | 8 | 2 | 8 |
| Right | 8 | 7 | 0, 3, 5, 6 | 9 | 3 | 4 |
| Right | 7 | 7 | 0, 3, 5, 6 | 9 | 2 | 5 |

The first row follows since a dimension-eight binary code of distance two
needs length at least nine. In the second row, length 12 is impossible by
radius-one packing, since $13>2^{12-9}$. The last row uses the following
graph argument.

A binary code of length 11, dimension nine and distance at least two has
a two-row parity check matrix with nonzero columns. Equal columns form at
most three classes. Each pair of positions within a class supports a
weight-two word, hence a tight rank-two mask. Make a graph with vertices
the factor pairs and edges the two-term decompositions of rank-two masks,
labeled by the corresponding mask. Within one class the factor pairs are
distinct, because repeating a pair would give a zero contraction. Thus
each class of size at least two defines a clique.

In each of the seven graphs the maximum degree is at most three. The
labels on **all** edges in four-cliques together span dimension four.
Two classes of size four would give six independent words, by taking a
three-edge star in each class. Their masks would be independent as well.
Hence at most one class has size four, and $4+3+3<11$. This rules out
length 11. The argument includes shorter lengths by zero padding.

On each side a nonzero factor occurs in at most two group supports, so
$\sum t\le34$. On the left the positive counts $1,3,7$ cost at least
$3,5,6$ positions respectively. Maximizing $a+3b+7c$ with
$a+b+c\le7$ and $3a+5b+6c\le34$ gives 36. On the right each group
contributes at most $3t/5$, giving 20 after rounding down. The residual
program uses the integer possibilities instead. A group can contribute
one for cost three or three for cost five. Under budget 34 the optimum
is 19, attained in this relaxation by six threes and a one. The two
singletons are the same mask and contribute at most one in total.

Every rank-three label of weight at most four is fully supported on at
least one side. Consequently there are at most $39+36+20+1=96$ short
words, or 95 with the improved right bound. Both counts contradict 99.
Thus **$R(P)\ge18$**.

## 4. Counting rank-four labels of weights up to six

Assume a decomposition of SS4 with at most 26 terms. For a regular left
support $U$, let $t$ count positions with $y_i\in U$ and $K$ denote
its four-dimensional space of masks. Let $K_0$ be the kernel on $K$ of
restriction to outside positions and $d_0=\dim K_0$.

The projected matrices $\bar y_i z_i^t$ on outside positions span at
least 18 dimensions. Otherwise a basis selected from them, with output
factors recombined, would express $P$ in fewer than 18 products. Outside
restrictions of words from $K$ are relations on those matrices, so

$$
t\le8,\qquad d_0\ge4-(26-t-18)=t-4.
$$

If $t\ge7$, then $d_0\ge3$ would require $t\ge R_3=9$. Hence $t\le6$
and $d_0\le1$ because $R_2=7$. At most one nonzero label per group is
fully supported. Each such label requires at least four positions,
and each nonzero factor belongs to at most two supports. Including the
singleton, at most $\lfloor 2\cdot26/4\rfloor=13$ rank-four labels are
fully supported on each side.

### Extending a support by one dimension

For any nonzero vector $e$ in the six-dimensional quotient by $U$, project
further modulo the line generated by $e$. All 63 checks give output
dimension 12 and minimum rank at least two. Every fixed factor pair is
offered by at most two rank-two masks. Length 14 would force at least
$2\binom52+\binom42=26$ weight-two words by distributing 14 nonzero
parity columns among three types. Incidence counting permits at most
$14\cdot2/2=14$ such words. Hence every extension has projected rank at
least 15, and at most 11 positions have $\bar y_i$ in the line of $e$.

Let $K_e$ consist of masks in $K$ with all active left factors in the
preimage of this line, and put $d=\dim K_e$. Across these at most 11
positions the right factors span at least $R_d$ dimensions. They have
at least $d-d_0$ independent relations as well. Indeed each contraction
from $K_e$ projects to zero modulo $U$, so $e$ tensored with the sum of
the right factors at its active outside positions is zero. The outside
restriction map on $K_e$ has kernel exactly $K_0$. Thus

$$ R_d+d-d_0\le11. $$

The excess $m_e=d-d_0$ is at most two in either case $d_0=0,1$. The
images of $K_e/K_0$ have disjoint position supports as $e$ varies, since
a binary line has only one nonzero vector. They all lie inside the image
of $K$ under outside restriction. Therefore $\sum_e m_e\le4-d_0$.

For a rank-four mask, define the left excess as the dimension of its
active left span modulo its left support. The masks in the group of
excess at most one, together with zero, form the union of the $K_e$.
Its nonzero count is

$$
2^{d_0}\left(1+\sum_e(2^{m_e}-1)\right)-1.
$$

This is at most six when $d_0=0$ and at most nine when $d_0=1$.
At most 13 regular groups have $d_0=1$. Including the singleton gives
at most $15\cdot6+13\cdot3+1=130$ rank-four masks of left excess at
most one.

## 5. Contradiction at length 26

Let $F,G,A_6$ count words of weights four, five and six respectively.
There are no rank-five masks. Every word of weight four or five comes
from rank four. Each four is fully supported on both sides, and each
five on at least one. Hence $2F+G\le26$.

All $F+G$ of these masks have left excess at most one. A rank-four mask
of weight six has either left excess at most one or zero right excess
by the inequality in Section 1. In the latter category there are at most
$13-F$ places left after counting the fours. The rank-four contribution
to $A_6$ is consequently at most $(130-F-G)+(13-F)$. The rest are tight
rank-six masks. The two-pass pricing calculation bounds their number by
123. The original maximum incidence of 106 drops to 35 after fixing
one position. The second pass uses the individual bounds, giving

$$
2F+G\le26,\qquad 2F+G+A_6\le266.
$$

Consider the radial weight function with coefficients
$b=(1254,446,234,101,47,15,5,0,\ldots,0)$ and its binary character
transform

$$
B(j)=\sum_{a=0}^j\sum_{c=0}^{26-j}
(-1)^a\binom ja\binom{26-j}c\, b_{a+c}.
$$

All 27 values are nonnegative and $B(0)=3\,192\,000$. For every subset
$t$ of the 26 coordinates, the sum of $(-1)^{|t\cap x|}$ over words
$x$ of the code is nonnegative. It is the code size when all signs are
positive and zero otherwise by translation. Multiply by $B(|t|)$ and
sum over $t$. The empty subset alone contributes $2^{16}B(0)$.
Expanding the transform and summing the characters over $t$ cancels
all unequal pairs of subsets. It leaves $2^{26}\sum_x b_{|x|}$. Hence

$$
1024(47F+15G+5A_6)\ge 3\,192\,000-1024\cdot1254=1\,907\,904.
$$

But $F\le13$ and

$$
47F+15G+5A_6
=17F+10(2F+G)+5(2F+G+A_6)
\le17\cdot13+10\cdot26+5\cdot266=1811.
$$

Multiplying by 1024 gives at most $1\,854\,464$, a contradiction by
**53,440**. This excludes every decomposition of length at most 26.

## 6. Scope of the Lean verification

The files import the existing code theory and are compiled separately
from the production library. Each theorem prints its axiom dependencies.
All fourteen report only `propext`, `Classical.choice` and `Quot.sound`.

* [TwoPass.lean](TwoPass.lean) proves the budget and cutoff lemmas and
  their two-level composition. It quantifies over actual words, candidate
  labels and eligible partners. The offer and minimum-cost conditions
  must be proved for the chosen matrix enumeration.
* [WeightBound.lean](WeightBound.lean) proves the binary character bound
  for arbitrary lengths, checks the 27 transform entries in the kernel
  and derives the contradiction for a length-26 code. Its tensor theorem
  `Sudriter.WeightDual.conditionalExclusion` uses the contraction axis
  first, proves the activation map gives such a code, and assumes
  dimension 16, minimum contraction rank at least four and the two
  displayed weight caps for every candidate expansion.

A complete kernel proof for the tensor would still need to instantiate
these lemmas. The remaining steps are the correspondence between offered
pairs and shortest bases, completeness of the minimum-cost recursion,
transport under the checked substitutions, the two parity-column
arguments, the support and outside-restriction dimensions, and certified
evaluation of the finite tensor data. The numerical result here depends
on reviewing these steps and running the independent checks.
