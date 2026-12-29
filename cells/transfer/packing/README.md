# Adding one representative at a time

[Exact goal](statement.goal) · [Proof generator](../packing.py) · [Goal audit](../audit_packing.py) · [Paper](../../Moving-digit/Moving-digit.pdf)

This proof replaces all three tally hypotheses in the [numerical merge](../README.md) with local conditions. It proves a lower bound for the parent score using the representatives. The remaining geometric task is to verify the conditions for the actual cells and field arithmetic and to compare with all the holes of the parent.

## Statement

Take $X>0$ with $H=\lfloor\log_2 X\rfloor\ge 2^{256}$. Use $0<K\le H$, $q=K^2$, $p=H^4$, $P=p^2$, $S=Pq$. Take $M,N\le H^{12}$ with $qN\le P+qHp$. A single free binary relation describes all the data. In this local lemma its arguments index the derived incidences and labels. It has a different interpretation from the relation on pigeons and holes in the final WPHP goal.

There are $M$ representatives. The first $S$ rows are parent rows. Row $bq+d$ says which representatives have reading $d$ for field pair number $b<P$. The next $q$ rows are children. Impose just the following conditions.

1. For each representative $j<M$, exactly one child $t<q$ has $R(S+t,j)$.
2. For each $j<M$ and $b<P$, exactly one $d<q$ has $R(bq+d,j)$.
3. For each child, its representatives, in order, receive fresh labels below $K$.
4. For each $i<j<M$, those parent rows $s<S$ on which both occur receive fresh labels below $N$.

In condition 3 the offset is $A(t)=S+q+tM$. In condition 4 it is $A(q)+(iM+j)S$. At offset $o$, receiving a fresh label at position $s$ means
\[
  \exists u<L\ \bigl(R(o+s,u)\land\forall a<s\ \neg R(o+a,u)\bigr).
\]
Here $L=K$ or $N$, respectively. Existence suffices, even if a position receives several labels. The counter of occupied labels increases at each hit. This proves both the child cap and the agreement bound.

For an application with $q\mid p$ one can take $N=p(p/q)+Hp$. For example, when the higher parts differ, at a field point where the two polynomials differ one can use the point and the high bits of the product of the multiplier with the difference. At an exceptional point use its rank among exceptional points and the multiplier. Constructing these labels in the actual field remains to be formalized.

Let $m_s(i)$ count the first $i$ representatives incident with row $s$, and set $r(a)=2Ku-u^2$ for $u=\min(a,K)$. Define

$$
 V=\sum_{t<q}r(m_{S+t}(M)),\qquad W(i)=\sum_{s<S}r(m_s(i)).
$$

The theorem supplies bounded prefix graphs for the rows, the parent scores and the child scores, with existence, bounds, uniqueness, zero and update for each. Under the four conditions every terminal reading satisfies

$$
 PV\le W(M)+2PqK .
$$

## Proof

Ownership makes the total child mass increase by one at every representative. Write $a_t=m_{S+t}(M)$. Thus $\sum_t a_t=M$ and $M\le qK$. Sum the nonnegative squares $(qa_t-M)^2$ to obtain $qV+M^2\le 2qKM$.

For the other side, let $G(i,j)$ sum $m_s(i)$ over parent rows containing $j$. For $i<j$ the increase on adding $i$ counts exactly the rows containing both. Put $T=P+qHp$. The fresh labels give $qG(j,j)\le Tj$. The inequality

$$
 r(a)+2K\le r(a+1)+1+2a
$$

holds also at and above the clipping point. Exactly $P$ rows contain $j$. Consequently

$$
 W(j)+2KP\le W(j+1)+P+2G(j,j).
$$

Inducting on $j$ gives $2qKPM+TM\le qW(M)+qPM+TM^2$. The numerical estimate $qHpK\le P$ now gives the conclusion. This approach bypasses the table of ordered pairs and the subsequent interchange of its two counts.

## Checking and size

From the repository root run

```bash
bash cells/transfer/replay.sh packing
```

This takes ordinary Python 3.10+, Bash, xz, and a C++17 compiler. The script regenerates the entire strict proof, compares the external goal byte for byte and checks it with [linecheck.cpp](../../../lk/leanless/orbit/linecheck.cpp). The [inputs](../inputs) are ordinary LK proofs of the short storage and prefix lemmas from the 16-layer construction. The writer copies the instantiated inferences into the output. The checker has no import, summation, label or substitution-of-predicates rule.

| Edition | Inferences | Bounded inductions | Sequent symbols with formulas expanded |
| --- | ---: | ---: | ---: |
| Generated strict, before removing unused work | 1,847,353 | 379 | |
| [Strict, reused premises](padded-strict.txt) | 666,559 | 87 | 12,726,816,041 |
| [Set, reused premises](padded-set.txt) | 214,962 | 87 | 3,697,835,130 |
| [Set, each premise used once](tree.txt) | 394,811 | 87 | 10,531,769,635 |

These are checked proofs with shared formula declarations. The last column counts the symbols in the expanded sequents, excluding rule arguments. The strict proof after removal of unused steps has maximum formula size 331,027 symbols and maximum quantifier depth 153. Its largest induction matrix is 55,942 symbols. The one-use set proof required cutting in 1,370 lemmas. A direct untrimmed conversion of that tree to atomic identity and explicit structural rules projects to 424,873,177 steps and about 1.90 TB before framing. That conversion has only been counted.

To reproduce the smaller editions use the [upstream tools](../../Two-ranks/README.md#rebuild-from-the-arithmetic-project). With ORBIT_TOOLS pointing to the compiled tools, run the following from the repository root with a fresh output directory.

```bash
bash cells/transfer/replay.sh packing ../packing
bash cells/Two-ranks/lk/countsize.sh ../packing padded
bash cells/Two-ranks/lk/treelike.sh ../packing
```
