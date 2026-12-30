# Counting through an XOR shift

For two test rows $F,G$ write $F(t),G(t)$ for their prefix counts, with the input indices in $[0,t)$. This [statement](statement.goal) constructs those counters. It proves that for any $n\le H^{12}$ satisfying the dyadic divisor criterion and any number $m$,

$$
\bigl(\forall x,y<n\quad y=x\mathbin{\mathrm{xor}}m
\ \to\ (R(F,x)\to R(G,y))\bigr)
\quad\Longrightarrow\quad F(n)\le G(n).
$$

Only bits below $n$ are used. A dyadic length is positive and every divisor larger than one is even. For each place $p<n$ dividing $n$, the bit of $x$ is one just when $p(2q+1)\le x<p(2q+2)$ for some $q\le x$. The bits of $x,y$ agree at $p$ exactly when the bit of $m$ there is zero. Every quantifier in this test is bounded. The [independent statement audit](../audit_xor_shift.py) reconstructs the bit test as well as both counter uses.

## Why intervals help

Allow two arbitrary starting positions $a,b$. The stronger conclusion for a matched pair of intervals of length $s$ is

$$
F(a+s)+G(b)\le G(b+s)+F(a).
$$

At length one, the pointwise implication compares the two increments. Otherwise write $s=2r$. If $p$ properly divides $r$ then $r/p$ is even, so adding $r$ leaves the bit at $p$ unchanged. The bit at $r$ distinguishes the two halves. According to the bit of $m$ there, compare the halves in order or in reverse order. Adding the two inequalities cancels both intermediate prefix counts. The induction is bounded and keeps no list of permutation values or partial sums.

The [application](../shifted/README.md) derives the dyadic condition from the least positive logarithm witness. This theorem itself only uses the divisor condition.

## Replay

Run `bash cells/transfer/replay.sh xor_shift`. The raw proof has 441,470 strict steps. Trimming gives 221,549 [strict](padded-strict.txt) or 87,528 [set](padded-set.txt) steps, with 28 inductions. The maximum quantifier depth is 86, or 82 inside induction matrices.

The checked [one-use set tree](tree.txt) has 139,716 inferences. With tree parameters 2 and 36 and identity trimming, the strict converter in counting mode projects 7,065,483 inferences, 6,948,450,886 sequent tokens and 3,181,527,684 argument tokens. At two bytes per token this would take about 20.3 GB before framing. The literal strict stream has not been replayed.
