# Four inductions after padding

The goal of `folds.lk` includes local assumptions about scores. Those assumptions are printed by `audit.folds` in the constructors of the independent checker. The certificate uses 44,722 primitive inferences, 27,118 syntax declarations and five bounded inductions, including the arithmetic used for padding. It supersedes the global price and coverage assumptions in `quarters.lk`. None of its inferences uses a summation schema.

Use the notation of the mathematical draft. Index the proper levels by $0,\ldots,J$, with **$J$ one less here than in the draft**. Assume $8\le q$, $J\le q$, $0<n\le h$, $E>0$. Put
$$
 B=q^9 E,\quad L=q^3E,\quad T=2B,\quad C=1+2qB^2,\quad \lambda=q^6E^2.
$$
All scores below are nonnegative. Scalar scores are integer numerators over $B$. For a concrete realization take $E$ divisible by $p^6$, to cover both a score whose denominator is $p^2$ and an average over $p^6$ labels after multiplying by $2B^2$. No divisibility is assumed in the derivation.

## Meaning of the tables

1. A mark at level $j$ names an interval with a particular sequence of outer projections, and its score $w/B$. Its identifier is below $K$. At level zero require $w\le L+E$ or a collision in the padded relation.
2. For a mark at level $j+1$, expose its $q$ children in order. A cover value $b_k$ is the score numerator of the union of the first $k$ current children. The final value is $w$. The empty cover is zero. For each additional child with current score $p/(qB)$ require $qb_{k+1}\le qb_k+p+E$. Here $p$ is the variable of the digital proof, unrelated to the size of the field. For this child choose a mark at level $j$ of score $a/B$, corresponding to its best further fold. Require the local tables below.
3. At the root, triggered by totality of the padded relation, use a separate cover whose parent identifier is $K$. Its length $r$ satisfies $4r=3q$. Its terminal value satisfies $L\le b_r+E$. All the same one-child and one-strip conditions apply.

The tables need no functionality premise. Every occurrence of a value must admit its required predecessors. One can supply a functional graph of the intended scores.

## The local comparisons

For a fixed child let $B_c$ denote its restriction to the first $c$ sections, and $U_{c,s}$ the union of those sections after applying fold label $s$. Read the pair of variables $(X_c,Y_c)$ as
$$
 2qB^2 M(B_c),\qquad 2B^2\operatorname{av}_s M(U_{c,s}).
$$
They lie below $C$. Require $X_0\le Y_0$, and $2Bp+Y_q\le X_q+2Ba$ at the end. The latter follows if $p$ is $q$ times the child numerator and $a$ is the best further fold. For the new section $c$ with unmoved numerator $H$, require
$$
 X_{c+1}\le X_c+2BH+\lambda,\qquad
 Y_c+2BH\le Y_{c+1}+z_c+\lambda .
$$
Here $z_d$ for $0\le d\le c$ is $2B^2$ times the average score of the new moved section intersected with $U_{d,s}$. Require $z_0=0$ and
$$
 z_{d+1}\le z_d+2UV+\lambda,\qquad U,V\le a+E.
$$
The witnesses $U,V$ are the numerators of the two unmoved sections in this pair. They are at most $a+E$ by containment after folding and invariance up to error. The last increment uses the two-section estimate (5) in the draft. The coefficient $\lambda/(2B^2)=1/(2q^{12})$ covers $q^{-13}$ and the comparison errors. The $X$ comparison uses the fixed section prefix, and the $Y$ comparison uses the pointwise union identity. The empty-score entries may be chosen exactly zero, as all the lists sample a constant test exactly.

## What the proof derives

First induct on $d$ to bound $z_d$ by $d(2(a+E)^2+\lambda)$. Next induct on $c$ to obtain
$$
 X_c\le Y_c+c\big(q(2(a+E)^2+\lambda)+2\lambda\big).
$$
This avoids a table of pair totals. At the end $q(q+2)\lambda\le BE$, which gives
$$
 2Bp\le 2Ba+2q^2(a+E)^2+BE .
$$
Assume the level-$j$ bound $a\le L+(2j+1)E$. The arithmetic gives $a+E\le 2L$ and $8q^2 L^2\le BE$. Thus $p\le a+E$. A third induction on $k$ gives $qb_k\le k(L+(2j+3)E)$. For $k=q$ cancel $q$. A fourth induction closes all levels. In the root cover, $4r=3q$ gives $L\le(6J+13)E$, contradicting $20(J+1)E<L$.

Only the original input rectangle and the local tables occur in the formula. Its single predicate has disjoint regions, since the input uses second coordinate below $n$ and table cells start at $n$. The four kinds of tables use first-coordinate residues modulo four. The calculations with approximate trees that should produce these cells, including the two-shear estimate, remain to be compiled and substituted. Substituting these tables into a proof for arbitrary $R$ requires a bounded formula that leaves the original rectangle unchanged.

## Two more local inductions in reveals.lk

The 55,308-inference variant has seven bounded inductions and 32,454 syntax declarations. Its target is reconstructed independently by `audit.folds(True)`. Every hypothesis above is retained except for the price of an individual pair
$$
 z_{d+1}\le z_d+2UV+\lambda .
$$
That inequality is now *derived*. Write $Q=q^2$, $\Delta=QE^2$, $L_*=q^{16}$, so $B^2=L_*\Delta$. The extra entries are below $1+B^4$. At the same address as the overlap numbers, use second coordinates starting at $n+C$ for the reveal records, then a disjoint range for the cancellation records. The row address identifies the relevant parent, child and pair of sections.

A sequence of marks from $0$ to $Q$ starts with $w_0\le2UV+\Delta$. For each later record require a predecessor and numbers $P',Z',X',Y'$ such that
$$
 w_{i+1}\le w_i+P'+\Delta,\qquad
 2P'\le3\Delta+Z',\qquad 4Z'+Y'\le3\Delta+X'.
$$
The last mark satisfies $z_{d+1}\le z_d+w_Q+\Delta$. For $X',Y'$ supply a marked pair at height $Q$. For every marked pair at height zero require $x\le y$. At height $k+1$ require two marked pairs $(a,b),(c,d)$ at height $k$, with
$$
       2x\le a+c+E^2,\qquad b+d\le 2y+E^2 .
$$
The first new induction gives $x\le y+kE^2$. Plugging in $Q$ gives $Z'\le\Delta$, hence $P'\le2\Delta$. A second gives $w_i\le2UV+(1+3i)\Delta$. Finally $(2+3Q)\Delta\le\lambda$ for $q\ge8$. This proves exactly the bound needed by the previous calculation.

**Intended witnesses.** Take $E=p^{64}$ in Section 14 of the draft. There are finitely many levels of rational products, averages and thresholds. For instance $PQf$ has denominator $p^4$ and $Qg$ has denominator $p^2$. Evaluating a prefix score for either can contribute another factor $p^2$, and a product test contributes the product of its two denominators. A half-difference contributes one factor 2, which divides $p$. All these quantities fit the chosen scale. The marks $w_i$ are $2B^2$ times the successive product scores in Section 4, padded by repetition. The extreme pair in the expansion of the odd square can be chosen by a bounded maximum. Its positive and negative parts, the latter translated by the cancelling fixed mask, provide the two comparison trees. Choose the signed score on that pair as the difference of those roots, as in Section 2. Equality of leaves is enough even though the two internal trees differ. Both trees may be padded using identical children, so that one common height $Q$ works. No path of $Q$ bits is needed in the padding. A record there can be specified by one original leaf and its value.

Only the implications between these comparisons are included in this primitive certificate. The expressions for the score tables and the derivation of the three local inequalities from the shear action are still mathematical arguments.

## Independent comparison in conditioning.lk

Here is the arithmetic form of the prefix argument. The primitive certificate contains 29,751 inferences, two bounded inductions and 18,248 syntax declarations. Its target constructor is `audit.conditioning()`.

A mark on a binary tree at height $k$, position $x<K$ carries $a,b,c,d\le B^2$ and $s,u,v\le B$. The first four channels satisfy local estimates
$$
    |2a-a_0-a_1|\le e_0
$$
and similarly for $b,c,d$ with errors $e_1,e_2,e_3$. Either $s=u$ at the parent and both children, or $u,v$ stay fixed on these edges and $|2s-s_0-s_1|\le F$. Put
$$
                        A=a+b+uv,\qquad C=c+d+sv.
$$
Assume $|A-C|\le D$ at the leaves. Bounded induction gives
$$
           2|A-C|\le2D+k(e_0+e_1+e_2+e_3+BF).
$$
At a root with $s=u$ this bounds $2|a+b-c-d|$. The child positions are $2x,2x+1$, so ordinary prefix trees can be used.

* With zero correction this is the four-term comparison for controlled bit flips. Pair a tree with its fixed bit translate, then use the same pair on the controlled composition. Swapping the two values at a leaf preserves their sum.
* For conditioning use the trees of $fW$ and $f_j W$ at $a,c$ and take $b=d=0$. At depth $k\ge j$, set $s=B f_k$, $u=B f_j$, $v=BW$. At shallower depths take all three auxiliary entries zero. The correction vanishes at the cut, so reset is available on an edge entering that cut. On an edge below it, the two weights are fixed. The leaf difference cancels exactly. Taking $e_0=e_2=2\theta B^2$, $F=2\theta B$ gives the bound $3N\theta$ for nonnegative tests.
