# A fixed interval formula and many concrete predicates

## One exact short sum

Let $h$ be the tape height, $B=b+1$ the radix, $U$ its address bound. The four frame assumptions are $h<b$, $B=b+1$, dyadic $B$, and a rank witness at height $h$ at most $U$. For the short theorem let $D=2^{17}$ and $H=h^D$. Assume also $1<B$, $0<h$, $HK<B$ and $N\le H$. A binary predicate $W(i,r)$ is total and single-valued among $r<B$, with every such value at most $K$. No lookup of an external table is part of an inference.

The conclusion provides the laws for a **particular** bounded formula $F(t,p)$. At every $t$ there is exactly one $p<B$ satisfying it and $p\le NK$. The initial value is zero and the next value for $t<N$ is obtained by adding the weight at $t$. Outside the prefix range the constructed graph returns zero. This last convention is useful for substitution. See the upstream [summation schema](https://github.com/coharuhi/idelta0-primes/blob/c0e96ef7f9ec05739d5f2c273185de1a427ec34d/lk/proof/library/wide_schema.py) for the exact order of the eleven hypotheses.

The elementary growth proof consumes a prefix graph for length $l$ and yields one for length $hl$. A tape of $h+1$ positions carries the boundary values of the $h$ blocks. Only one lower graph occurrence is needed in the row condition. Copying that entire arithmetic proof 131,072 times would still be expensive.

## Stabilization

Use an extra numerical argument $l$ for the interval length. Let $F_0(l,s,t,v)$ be the seed, which reads the weight at $s$ if $s<t$ and returns zero otherwise. To define $F_{k+1}$, use the same seed for $l\le1$. For $l>1$, require a $q\le l$ with $h>0$, $l=hq$, and the ordinary growth-tape condition with child graph $F_k(q,\cdot,t,\cdot)$. At the point of use the child start and length are locally bound to their intended values. The proof file contains the actual nested bounded formulas. The indices on $F$ are an external description of finite syntax.

The useful pair of sequents expresses

$$
 l\le h^k \quad\Longrightarrow\quad
 F_{k+1}(l,s,t,v)\ \longleftrightarrow\ F_k(l,s,t,v).
$$

At zero use $l\le1$. For the step, $l=hq\le h h^k$ and $h>0$ imply $q\le h^k$. Transport both directions of the preceding implication through the single path in the formula where the child changes. Swap them when crossing a negation. The local equality for the child length is where the guard is transferred. A second transfer consumes the divisibility guard. This works even if no valid block decomposition exists. Both outer formulas then have the same false nontrivial branch.

The length term uses the binary expansion of the exponent. Reassociating duplicate powers costs a bounded amortized number of equations per layer. The writer emits primitive equality, propositional, quantifier and cut inferences for all transfers. The full prototype uses about 498 inferences per layer for stabilization. The literal syntax still grows linearly in $D$.

## Reusing growth by cuts

Write $I(l,c)$ for the five interval laws applied to the **same formula** $F_D(l,s,t,v)$, guarded by $c<B$. The seed yields $I(1,K)$. When $h>1$, $l>0$ and $hl\le H$, the new child length is $l\le h^{D-1}$. The final stabilization step therefore identifies the child $F_{D-1}$ with $F_D$ there. One copy of the arithmetic tape proof now gives

$$
 I(l,c)\quad\Longrightarrow\quad I(hl,hc).
$$

Compose the universally quantified implication with itself, retaining the upper bound. Seventeen such doublings give $I(H,HK)$. The case $h=1$ uses the seed directly. Clip at $N$ to obtain the prefix theorem. The 65,464,954-inference run used $W=R$ and the ordinary Python checker.

This technique leaves $2^{42}$ layers for a literal wide exact sum. It does not by itself make a wide proof practical. The [short-list construction](FlatAverages.md) addresses the smaller interface actually consumed.

## One proof for many predicates

At each nesting depth, scan every affected graph declaration as well as each theorem application. Group weight bodies by syntax after abstracting maximal numerical terms independent of the currently bound names. Equal columns of actual numerical arguments can share a slot. The catalogue checks reconstruction of every original expression. This grouping uses only syntactic equality.

| Nesting depth | Applications | Graph declarations | Distinct argument triples | Templates | Max scalar slots |
|---|---:|---:|---:|---:|---:|
| 1 | 170 | 8,551 | 1,213 | 51 | 55 |
| 2 | 68 | 3,113 | 1,203 | 23 | 138 |

For templates $P_k$ use the weight $\bigwedge_k (j=k\to P_k)$. In the emitted formula the index and value of $P_k$ are explicitly bound to the arguments. There is one growth proof per such family. On specializing the selector to $k$, elementary inequalities of numerals discharge the other clauses. Only the exposed weight premises and conclusion need to be transported through this equivalence. The graph in the conclusion retains the full selector.

The graph encloses the frame and scalar parameters under bounded equalities, for example $\exists z<u+1\,(z=u\land \cdots)$. This prevents expanding a whole tower during each later equality transport. There is a subtlety about functionality. Two witnesses may be given by two separate enclosed runs. Rather than rewriting one through the entire tower, show that each possible successor descends from some predecessor in its own run. Bounded induction at the common prefix length then proves uniqueness. Above $N$ both runs are zero.

At the next depth each inner call is represented during classification by its template index, the seven numerical arguments and the relevant scalar values. The graph that the checker receives is still the actual expanded lower formula. The generator's references to retained syntax can be wrong without compromising the checker. A wrong reference must still satisfy each inference and the prescribed final sequent.

## What was spliced

The first proof was closed on its own and then its end marker was removed. The adapter projects the needed conclusions, provides identities and proves transports. The second layer keeps an identity for the lower formula while the other sequent references are compacted by `keep`. There are two endings after this prefix. One derives the joint conjunction with no derived symbols. The other translates the actual WPHP suffix, redirecting each replaced use and leaving the other calls intact. The extended checker checks all remaining WPHP steps against the original fixed goal.

An important limitation is the number of different outer numerical environments. A linear extrapolation from two levels omits the increase in scalar parameters, the cost of the new weighted predicates and changes needed for the wide calls. There is no measured end-to-end primitive size estimate yet.
