# Every output-line quotient of SS4 has rank at least 24

This check uses the [input-quotient collision argument](../SS4-25-proof-v1.md) and gives an independent route to the same output-line result as the [triple count](../agent3-lifting-31/lower.md). See [Rust code](output_quotients.rs) and [the saved run](output_quotients.txt).

Fix any nonzero output direction $z$, viewed as a four by four matrix. Choose a nonzero column $m$ of $z$. Contract A by the symmetric input $mm^t$. Before projecting out $z$, the resulting map has rank four, so it remains nonzero after projection. If the output quotient had rank at most 23, some surviving A factor $x$ would satisfy $x(mm^t)=1$. Killing this factor would give rank at most 22.

The dual output masks of this double quotient are the masks in $z^\perp$ for the A quotient by $x$. Its output dimension is 15. Restriction to this hyperplane cannot increase any incidence count. It preserves any lower bound on the minimum contraction rank, also after further projection on A.

The Rust verifier reconstructs all 1,023 first A quotients and scans 65,535 nonzero masks for each. The 15 possible choices of $m$ give 512 directions each. There are three cases in each cover.

| A directions per cover | Full-space rank-three count | Restricted rank-three bound | Maximum joint support bound | Collision upper | Required |
|---:|---:|---:|---:|---:|---:|
| 476 | 0 | 0 | 8 | 132 | 147 |
| 8 | 16 | 16 | 4 | 114 | 126 |
| 28 | 30 | 14 | 8 | 114 | 126 |

For distance at least three, the $22+\binom{22}2=253$ nonempty errors of weight at most two occupy 127 nonzero cosets. At least 126 unordered collisions are necessary. If distance is at least four, the 22 singleton syndromes cannot contain a pair. This leaves 105 classes for 231 pairs, with minimum $84\binom22+21\binom32=147$ collisions.

In the first row the maximum number of short words is $22\cdot8/4=44$. In the second it is $16+22\cdot4/4=38$. As usual each short word gives three collisions.

For the third row the verifier recovers $x(S)=a^t S b$ with $a,b$ nonzero and distinct. The 30 rank-three masks are exactly $av^t$ and $bv^t$ for nonzero $v$. Because $x(mm^t)=1$, both $a^tm$ and $b^tm$ are one. Thus $z^ta$ and $z^tb$ are nonzero. Precisely seven nonzero $v$ per family give a mask perpendicular to $z$. This accounts for 14 masks. The two-dimensional A subspace containing all pairs with incidence above four still leaves minimum rank three after projection and restriction. The projected radius-one packing inequality for dimension 15 forces at least 20 outside terms. There are at most $(20\cdot4+2\cdot8)/4=24$ tight fours. In total at most 38 words are short.

The contradiction applies to every $z$. The checker evaluates the restriction conditions for $65{,}535\cdot512=33{,}553{,}920$ branches using the precomputed spectra. It never assumes a particular output orbit or a rank-32 decomposition. The output-line ranks are still not known exactly.
