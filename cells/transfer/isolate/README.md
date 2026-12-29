# Isolating a good polynomial by one evaluation

[Statement](statement.goal) · [Audit](../audit_isolate.py) · [Proof](../isolate.py) · [Section 7](../../Moving-digit/Moving-digit.pdf)

Here is the combinatorial part of the argument. There may be as many as $X$ competitors. The proof never counts this set or stores a list of the competitors. It uses the actual correctness bits to test whether a competitor is good.

Let $H=\lfloor\log_2 X\rfloor\ge2^{256}$ for $X>0$, $p=H^4$, $P=p^2$, $n=2P$, $2\le p$, $d\le p$, and

$$
 2pPd<b^2 .
$$

At offset $o$, $R(o+t,v)$ says that competitor $v<X$ is correct at $t<n$. It is good if its score is at least $P+b$. The theorem gives a bounded prefix graph for this score and proves its five laws. $R(o+n+s,v)$ says that competitor $v$ agrees with the target at point $s<p$. This relation is called a root below.

## Two pointwise hypotheses

* For each $v<X$ the roots receive fresh labels below $d$. Use offset $A(v)=o+n+p+vp$.
* For different $v,w<X$ that each have at least one root, the positions where their correctness bits agree receive fresh labels below $P+pd$. Use offset $A(X)+(vX+w)n$.

The [label convention](../packing/README.md#statement) requires a label unused at earlier positions. The check derives the cardinality bounds. It concludes that **there exists a point with no good competitor agreeing there**. To apply this to polynomials, enumerate competitors other than the target. Unused codes can have no roots. Their correctness patterns are then irrelevant.

## The finite matrix estimate

[Separate statement](../agreement/statement.goal) · [Audit](../audit_agreement.py) · [Proof](../agreement.py)

For a matrix with $n$ positions and $p$ columns, mark at most $d$ exceptional columns $i$ for each fixed $j$. For any unmarked pair, at most $P+pd$ positions have equal correctness bits. Then some column has score below $P+b$. The marking need not be symmetric.

The bits are $R(o+t,i)$ and the marks are $R(o+n+j,i)$. The two label bounds use offsets $A(j)$ and $A(p)+(jp+i)n$, respectively. Both the marked columns for a fixed $j$ and the equal positions for an unmarked pair need fresh labels. In the application a mark means the two selected competitors coincide.

Write $m_t$ for the number correct at position $t$, $M=\sum_t m_t$, $Z=\sum_t m_t^2$. For a fixed column $j$ let $G_j$ sum $m_t$ over the positions where $j$ is correct, and write $C_j$ for its score. The identity $2xy+1=[x=y]+x+y$ for bits gives

$$
 2G_j+pP\le 2dP+M+pC_j .
$$

Inducting on the columns gives $2Z+p^2P\le 2pdP+2pM$. The induction builds $Z$ as a sum of the products of final and current row counts. Summing $(n m_t-M)^2\ge0$ gives $M^2\le nZ$. If all columns are good then $M\ge p(P+b)$, so

$$
 p^2 b^2\le(M-pP)^2\le 2pdP^2 ,
$$

a contradiction.

## How a list is avoided

Suppose no evaluation isolates the target. For each point $s$, bounded minimization supplies a least good competitor with a root there. The proof substitutes that selection formula into the correctness matrix. Whenever two selected codes coincide the root labels bound the repetitions. Different selections inherit the second label bound. The matrix estimate now contradicts the actual scores.

## Checking

From the repository root run

```bash
bash cells/transfer/replay.sh agreement
bash cells/transfer/replay.sh isolate
```

The second command includes the matrix argument. The trimmed proofs have the following sizes. Sequent symbols count every formula occurrence in full, with reused premises and without rule arguments.

| Proof | Strict steps | Set steps | Inductions | Maximum matrix depth | Strict sequent symbols |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Matrix](../agreement/padded-strict.txt) | 650,820 | 207,185 | 85 | 149 | 12,907,840,738 |
| [Isolation](padded-strict.txt) | 743,112 | 234,035 | 97 | 217 | 77,832,731,418 |

The isolation proof in its generated form has 2,007,458 strict steps. The largest formula after trimming has 2,722,653 symbols. The checker uses shared declarations.
