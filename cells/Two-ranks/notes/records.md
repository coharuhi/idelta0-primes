# Arithmetic of the four table theorems

These are implications in arithmetic with one free binary relation. The antecedents are laws of finite prefix tables, expressed using ordinary formulas. There is no new inference rule. The prefix laws are conditional, so a table whose entries have not been formally identified with these counts is still a gap in a full derivation. None of these results uses the short counter theorem as an axiom.

A record of kind $k$ at index $j$ with values $(u_1,\ldots,u_l)$ means $R(aj+k,\mathrm{pack}(u_1,\ldots,u_l))$ with entries below $B$. Use $a=3$ in the merge and $a=4$ everywhere else, including the three-table one-bit comparison. To pack the values, start at $u_1$ and repeatedly multiply by $B$ and append the next value. The values in every cited terminal record are required below $B$. At index zero every additive table starts from zero. The two comparison tables in the sampling argument have their own base cases. For every record at $j+1$ there is some preceding record at $j$ and auxiliary entries below $B$ with the stated changes. The quantified index need have no global bound. Restrict a realizing table to the intended finite range by giving it no records past its end. These laws ask for no uniqueness or totality apart from the terminal records and their predecessors.

## The merge

Use three tables and the parameters in order $q,K,P,T,U,B,M,V,W,E$. The terminal records and increments are as follows.

| Kind | Terminal index and value | Increment |
|---|---|---|
| 0 | $q:(M,V)$ | $(x,2Kx-x^2)$ with $x\le K$ |
| 1 | $Pq:(PM,PM+E,W)$ | $(m,m^2,2Kb-b^2)$ with $b\le K$ and either $m\le b$ or $b=K$ |
| 2 | $M^2:E$ | $x\le T$ |

With $q>0$, $UqK\le P$, and $qT\le P+U$, the conclusion is $PV\le W+2PqK$. The first table uses the tangent bound obtained by adding $(qx-M)^2\ge0$. At the end $qV+M^2\le2qKM$ and $M\le qK$. In the second, the clipping inequality gives $2KPM\le W+PM+E$. The last table gives $E\le M^2 T$. In the intended application $P=p^2$, $T=p^2/q+Hp$, $U=qHp$. The last table is indexed by ordered representative pairs, with zero contribution on the diagonal. The displayed hypotheses hold for the earlier choice $q=H$. The proof generator is cells/local.py.

For the moving-digit argument, $q=K^2$ and the substitution above would require $Hq^2K\le p$, which fails. The [paper](../../Moving-digit/Moving-digit.pdf) uses $HqK\le p$ in Sections 2 and 17. In the notation of these tables one can replace $UqK\le P$ by $UK\le P$ in the mathematical argument. Indeed $qE\le (P+U)M^2\le PM^2+Pq^2K$ because $M\le qK$. Adding the first two terminal inequalities after scaling gives $PqV\le qW+PqM+qE-PM^2\le qW+2Pq^2K$. The [new strict LK proof](../../transfer/README.md) proves the bound at the intended parameters directly with $qx\le P+qHp$ for each agreement increment $x$. The distributed `merge` stream proves the earlier statement.

## The identifying point

A prediction consists of two bits at each coordinate $(x,u)$. The sign bit is compared with both. For tests $A_0,A_1$, predict zero when $A_0=1$ and one otherwise in the first comparison. In the second, predict one when $A_1=1$ and zero otherwise. For sign bit $b$, the number of matches is $1+A_b-A_{1-b}$. Being good at inverse error $e$ means matching a fraction at least $(e+1)/(2e)$ of the doubled domain.

Use four tables with parameters $p,d,e,B,m,s,z$. Think of the list of $p$ other good polynomials, one through each point of the target polynomial, as in the identification argument. The common coordinate domain has size $2p^2$. The terminals share values that can be obtained by interchanging short sums.

| Kind | Terminal index and value | Increment |
|---|---|---|
| 0 | $p:m$ | $x$ with $2ex\ge (e+1)2p^2$ |
| 1 | $2p^2:(m,s)$ | $(a,a^2+b^2)$ with $a+b=p$ |
| 2 | $p^2:(s,z)$ | $(x,c)$ with $2x\le 2p(p+d)+2cp^2$ |
| 3 | $p:z$ | $x\le d$ |

In order these count matches by polynomial, matches and pair agreements by coordinate, agreements and equality marks by ordered pair, and equal candidates by first member. For distinct candidates use $c=0$ and the root bound. For identical candidates $c=1$ suffices. At most $d$ candidates equal a given one because they differ from the target polynomial. The second table uses the square $(2ea-(e+1)p)^2\ge0$. Combining its inequality with the others and cancelling positive factors proves $p\le 2de^2$ whenever $p>0$. This contradicts the field size. The proof generator is cells/pins.py.

The bridge from the actual field and tests to these tables is mathematical. The fully written derivations check all the arithmetic from the explicit hypotheses in this note.

## One changed bit for two different list lengths

The theorem `bridge` uses three kinds of records. Its parameters in order are $P,N,t,D_0,D_1,B,K,C,U,V,x,y$. Take $P=p^2$ seeds in the shorter construction, or $P=p^3$ in the first version. There are $N=p^3$ masks on a free row. The count errors $D_0=P\eta$, $D_1=N\eta$ are integers. The desired bound concerns counts $U,V$ on the unshifted seed list for the two tests. Use $B$ as a sufficiently large digit radix for the records. The address is $4j+k$ in all three tables.

* Kind 0 at $j$ has values $(x,y)$ for one menu test on two seed shifts differing only in their first $j$ bits, with the first $j$ choices filled. At zero require $x\le y$. A record at $j+1$ has two preceding records $(a,c)$ and $(b,d)$ at $j$ and satisfies $2x\le a+b+2D_0$ and $c+d\le 2y+2D_0$. The paired shifts are aligned by the next bit. Induction gives $x\le y+2jD_0$.
* Kind 1 has values $(c,d,u,v)$ for fixed unshifted counts $c,d$ of the two tests. At zero require $u=v=0$. Each step adds $(x,y)$ to the last two entries, leaving $c,d$ unchanged, with kind 0 records $(c,x)$ and $(y,d)$ at $t$. The new contributions come from the next free-row mask. The invariant is $jc+v\le jd+u+4jtD_0$.
* Kind 2 has values $(u,v)$, again starting at zero. Each step adds $(x,y)$ with $x\le y+2D_1$. This adds a seed, counting masks on its free row. The free-row estimate uses the two orientations of the choice lemma.

The terminals are kind 1 at $N$ with $(U,V,x,y)$ and kind 2 at $P$ with $(x,y)$. Matching the last two values amounts to interchanging the sums over masks and seeds. With $N>0$ the two invariants give
$$
 NU\le NV+4NtD_0+2PD_1.
$$
Assume $K(4NtD_0+2PD_1)\le NC$. Multiplication by $K$ and cancellation of $N$ give $KU\le KV+C$, as required in the flip clause of Section 13. At a tick with no changed bit this holds immediately.

## An average over many masks

The earlier theorem `sampling` takes parameters $P,t,D,B,K,C,U,V$. In the preceding construction put $N=P$ and $D_0=D_1=D$. Add a kind 3 record $(u,v)$ at $j$, starting from zero. Each contribution $(c,d)$ must have kind 1 and kind 2 terminal witnesses at $P$, respectively $(c,d,x,y)$ and $(x,y)$ for the same $x,y$. The terminal kind 3 entry at $P$ is $(U,V)$. Now the budget is $KP(4t+2)D\le C$ and $P>0$. The conclusion is again $KU\le KV+C$. In this case $U,V$ are totals over both a mask and a seed index.

All four exact first-order statements are reconstructed independently in `tools/audit_records.py`. In particular every record law is an implication from the presence of a record. None asserts that an arbitrary relation is itself an array of prefix sums.
