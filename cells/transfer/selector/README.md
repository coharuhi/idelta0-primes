# Packing the identifying evaluations

[Statement](statement.goal) · [Audit](../audit_selector.py) · [Rank proof](../catalog.py) · [Packing proof](../selector.py)

The [preceding step](../route/README.md) obtains a short certified test or a long test with more than $r$ certified slices. Here the short outcome gives a code below $p^2$. The long outcome gives **one number below $BX$** holding $r+1$ triples. $B<X$ is the arithmetic tape base supplied by the capacity proof, unrelated to the paper's bit count of the same name. The code excludes the test index. The proof also shows that each transmitted evaluation singles out the intended candidate.

## Inputs

Use the preceding score and certification definitions. The parameters after $X,H$ are $T,b,m,l,\mathrm{base},\mathrm{stride},r,V,U$. Here $V$ starts the new value tables. $U$ bounds the candidate indices and test addresses, replacing $X$ in these roles throughout the choice and isolation formulas. It can be much larger than $X$ when a single polynomial needs more than $H$ bits. Assume $2\le p$ and $(r+1)^2\le H$. There is no input law about storing a sequence or finding its digits.

For a marked test, on each indicated table $o$ the following pointwise information is required. Write $a=V+o(p+1)$. A target flag is $R(a,u)$. Evaluation at $s$ with result $z$ is $R(a+1+s,pu+z)$.

* There is a flagged $0<u<U$ whose correctness column dominates column zero, the reference column.
* For every $s<p$ this candidate has a value $z<p$. Any different positively indexed candidate below $U$ with that value at $s$ has a root flag there.

A candidate passes if it is positively indexed below $U$, gives the reported value and scores at least $P+b$ on the $2P$ predictions. Only these three tests are used to recognize it. Neither the target flag nor any root flag enters that rule. The proof derives the score comparison from the bits. Isolation then rules out any other passing candidate.

## Why the tape exists

If no certified slice starts with prefix count $i$, induction keeps the count at most $i$. Thus if the final count exceeds $r$, for each $i\le r$ there is a certified $y$ with count $i$ just before it. Two different ranks cannot have the same $y$, by uniqueness of the prefix graph.

The capacity proof gives $H^{12}\le h^{16}$ for the tape height $h$. Hence $r+1\le h$. The [arithmetic tape proof](../../../lk/certs/curves/tape.lk) is copied as primitive lines. Its update writes a new slot and preserves the earlier digits. Bounded induction fills slot $i+1$ with $p(py+s)+z<B$ at the requested rank. Slot zero is zero. For the short outcome use $ps+z$ directly.

Run `bash cells/transfer/replay.sh selector` from the repository root. The generated proof has 719,404 strict inferences. With unused lines removed the [strict](padded-strict.txt) and [set](padded-set.txt) proofs have 348,281 and 121,568 steps respectively, each with 44 bounded inductions. The strict sequent total with formulas written in full and premises reused is 7,126,702,349 symbols.

This covers the advice step in Sections 7 and 7.1 under the stated local conditions. It leaves the construction of the field and the interpretation of the correctness and value tables open.
