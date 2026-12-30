# One key for all slices

[External statement](statement.goal) · [Proof](../ledger.py) · [Statement audit](../audit_ledger.py) · [Combined contradiction](../indexed/README.md)

This lemma turns the [public long test](../long_tests/README.md) into the precise input of the existing [prediction calculation](../slices.py). It uses the doubling proof's parameters $p=H^4$, $P=p^2$, $U=p^3=2^w$, $X=2^H$ and $H\le d^3$. The public tests have $L=p^4$ possible numbers. The keys are bounded by $M=2LHX^4$.

## Hypotheses

The public test family and the bit rule have fixed addresses. For every $h<M$ and $y<p$, use the combined proof's long offset $o(h,y)$. At every $t<P$ put $x=yP+t$. Require that correctness of the first prediction at $x$ implies $R(o+t,0)$ and correctness of the second implies $R(o+(P+t),0)$. Here the predictions are the negation of the first public test result and the second result itself. These are pointwise implications about the reference column.

Now fix a seed, a row of index $i<H$, a test number $f<L$ and a pair of rows $g,g+P$. Let $D_0,D_1$ be the results of $f$ on the generated word and its flip. In one fixed order, possibly reversed, assume for all $x<U$ that

$$
 R(g,x)\to D_0(x),\qquad D_1(x)\to R(g+P,x).
$$

No key is supplied with $g$.

## Conclusion

There exists $h<M$ such that **for every** $y<p$ and $t<P$ we have

$$
 ((R(g,x)\to B_0)\land(\neg R(g+P,x)\to B_1))
 \ \lor\
 ((R(g,x)\to B_1)\land(\neg R(g+P,x)\to B_0)),
$$

where $B_0=R(o(h,y)+t,0)$ and $B_1=R(o(h,y)+(P+t),0)$. This is precisely `Advice.predictions` for the two rows at offset $yP$. The proof constructs the key using the tables of the fixed seed. It proves $yP+t<p^3$ and composes the directed comparisons with the correctness implications. The order at each point is free to change. The index is chosen before the slice.

## Replay

Run `bash cells/transfer/replay.sh ledger`. The [trimmed strict proof](padded-strict.txt) has 111,255 inferences, 16 inductions and 2,986,345,228 sequent symbols with premise reuse. The [trimmed set proof](padded-set.txt) has 49,370 inferences. Both were checked, as was the [one-use set tree](tree.txt). The full strict tree projects to 38,404,535 inferences and 47,597,741,668 tokens after identity trimming. This projection was computed in counting mode.
