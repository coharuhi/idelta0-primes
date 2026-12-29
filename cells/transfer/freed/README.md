# From the merge witnesses to a biased choice

[Goal](statement.goal) · [Audit](../audit_freed.py) · [Paired lists](../bias.py) · [Freeing a row](../freed.py)

This theorem includes the [unmasked induction](../drift/README.md). It derives a violation of one of the two choice bounds of Sections 4–5 from the local data, including the structure of the sample construction. It has no premise comparing means, no assumed law about sums and no assumed large change. The bit tables and their local properties are hypotheses. Actually constructing the tables and ruling out the excess by decoding are separate obligations.

## What it finds

Use all the numerical hypotheses and five local premises of the unmasked induction. Write $T$ for the number of short-seed bits, $d$ for the short error in counts, and require $(4T+2)d\le E$. Use $P=p^2$ and $D=p^3$. For the intended application $d=\eta P$. Write $C_n(k)$ for the count of $R(k,u)$ over $u<n$. Two first-argument addresses $m,l$ mark the permitted short and long tests.

The conclusion offers one of two witnesses.

* For some $i<T$ and $g<X$ with $R(m+i+1,g)$, either $C_P(g)>C_P(g+2)+2d$ or $C_P(g+3)>C_P(g+1)+2d$.
* For some $k<X$ with $R(l,k)$, we have $C_D(k)>C_D(k+P)+2pd$.

In the intended construction the two rows in each comparison correspond to a choice and its complement. An advantage over the complementary test is twice the advantage over their fair mean. The theorem supplies the two numerical readings witnessing the strict inequality.

## Additional pointwise premises

**Paired lists.** Interpret $R(m+i,g)$ as marking a pair at level $i$ with rows $g,g+1$. At level zero the first row implies the second pointwise. At each higher level $i+1\le T$ there are two pairs $r,s$ at level $i$. All marked indices used here are below $X$. At every position below $P$ require the following two comparisons.

* The bits in rows $(g,g+2)$ are dominated by those in $(r,s)$ after a possible swap.
* The bits in rows $(r+1,s+1)$ are dominated by those in $(g+1,g+3)$ after a possible swap.

A comparison allows the direct or crossed pair of implications. The order can depend on the position. The application uses the two values of the next seed bit and matches the shifts so the children differ only on earlier bits.

**Freeing a row.** Consider any directed comparison in the [tick conclusion](../drift/README.md#statement), even if its change is small. Write the two sample columns as $X_0(u),X_1(u)$ in the indicated direction. There is a bank $c<X$. For every $u<P$, the index $k=cP+u$ is below $X$ and is marked by $R(l,k)$. Write

$$
 Y_0(u,z)=R(cP+u,z),\qquad Y_1(u,z)=R((c+1)P+u,z).
$$

For every $z<D$ there are two level-$T$ pairs. One compares $X_0$ with $Y_0(\cdot,z)$, the other compares $Y_1(\cdot,z)$ with $X_1$. To compare $A$ with $B$ require some marked $g<X$ with $A(u)\Rightarrow R(g,u)$ and $R(g+1,u)\Rightarrow B(u)$ for each $u<P$.

## Derivation

If no short witness exists, each marked pair at level $i$ satisfies $C_P(g)\le C_P(g+1)+2id$. At a successor, sum the two child inequalities and use both bounds on the complementary choices. Cancel two. This induction never counts the set of shifted seed words.

If no long witness exists, the difference between the two free-row totals is at most $2pdP$. For each of the $D$ columns the two comparisons with the original tests cost at most $2Td$ each. Thus the original difference times $D$ is at most $4TdD+2pdP=(4T+2)dD$. Since $D>0$, no directed tick can exceed $E$. This contradicts the preceding theorem.

## Checking

Run `bash cells/transfer/replay.sh freed` from the repository root. The full generated proof contains 3,119,874 strict steps and 647 bounded inductions. After removal of unused inferences there are [1,142,395 strict steps](padded-strict.txt) or [330,853 set steps](padded-set.txt) with 172 inductions. The maximum induction depth is 148. Counting every formula occurrence in the strict sequents gives 22,141,804,863 symbols. Both versions use shared syntax and can reuse premises. No literal strict tree size is claimed.
