# A simultaneous prediction bound without a binomial table

Here is a replacement for the tail estimate and the ranking argument in §2 of
[FlatAverages.md](FlatAverages.md). It works with a general binary predicate
$R(t,i)$ in bounded induction. The proof writes only ordinary primitive
inferences. This section documents the actual guard conventions in
`predict.lk`. The later certificates specialize the numerical hypotheses and use the
weighted version of this conclusion.

## The claim

Take $s=b+1$, $A=2s^2$, $m=dA$, $J=m+d(s+1)$, $\tau=d(s+2)$.
Write $[K]=\{0,\ldots,K-1\}$. A prediction word $t<K$ has bit $1$ at
$i<m$ just when $R(t,i)$. When $K\le 2^{d-1}$, one can choose an $m$-bit
word $x$ with agreement count $k_t$ satisfying
$$
                 2s k_t < m(s+2)\qquad(t<K).
$$
For one illustrative specialization use $r=8d$ and $s=2r$. Then $m=r^3$ and $2k_t-m<m/r$. Taking both
orientations of the two completions of a signed test proves the thinning bound
of §2. Here the available saving is $d=r/8$, so the earlier budget $r/16$
is more than sufficient. The final product proof instead uses $s=d=r$
and the weighted estimate in [Thinning.md](Thinning.md).

The agreement formula contains two actual tapes. At time zero both have
value zero. If the current prefix is $x_i$ and its score is $k_i$, the
next pair is $2x_i+e$, $k_i+[e=R(t,i)]$ for one binary digit $e$.
Reading at time $m$ yields $x$ and $k_t$. This convention processes
the most significant digit first.

## Space and numerical hypotheses

The certificate takes the arithmetic tape frame from
[admissibility.md](../admissibility.md), a radix $D$, height $h$,
predecessor $D-1$ and bound $U$. The tape read formula is the least
rank formula followed by one digit extraction. Parameters are ordinary
numbers. There is a doubled number $N=2B$ with $1<B$, $m\le h$,
$N<D$, and a tape from $1$ to $N$ doubling on every step through $m$
with entries at most $N$. The path registers use a common bound $C$
with $1<C<D$, $N<C$ and $m<C$. The test family has size $K$.

A second tape through $J\le h$ supplies positive entries $z_q<C$
doubling at each step. Only the ratios of these entries matter.
The inputs $p_0=z_J$ and $p_1=z_\tau$ have $\tau\le J$. Both tapes
are bounded by $DU$. Put $F(v)=2A^2+(A+v)^2$. The remaining hypotheses
use an integer stride $P$:
$$
 0<P,\qquad KP\le B,\qquad p_0F(0)<C,\qquad
 p_0 F(0)\le p_1 F(0)P.
$$
These are explicit hypotheses of the raw certificate. For the intended
parameters take $z_q=2^q$, $B=2^{m-1}$ and $P=2^{m-d}$, since
$J-\tau=m-d$. A tape of $O(m)$ places with $O(m)$ bits per place suffices.
All needed exponents lie below the supplied capacity. In particular this
does not suppose unrestricted binary exponentiation is total.

## A quadratic weight

At prefix length $i$ with $k$ agreements put
$$
 p=(m-i)(A+s+1)+2s k,\qquad
 W(p)=z_q F(v)\quad\text{for }p=Aq+v,\quad 0\le v<A .
$$
The certificate defines $p$ by moving the term involving $i$ to the other
side of the equality. The parent phase is $p=x+A+s+1$ and its two child
phases are $x,x+2s$ in some order. They are nonnegative and strictly
smaller than the parent. The key inequality is
$$
                 W(x)+W(x+2s)\le W(x+A+s+1).
$$
Write $x=Aq+l$. There are three cases.

| Condition | Parent remainder $v$ | High child remainder $r$ | Required comparison |
| --- | --- | --- | --- |
| $l+2s<A$ | $l+s+1$ | $l+2s$ | $F(l)+F(r)\le 2F(v)$ |
| $l+s+1<A\le l+2s$ | $l+s+1$ | $l+2s-A$ | $F(l)+2F(r)\le 2F(v)$ |
| $A\le l+s+1$ | $l+s+1-A$ | $v+s-1$ | $F(l)+2F(r)\le 4F(v)$ |

For example, without a boundary crossing the excess on the parent
side is $4(A+v)-2(s^2+1)$. Crossing the upper boundary costs an
additional $r^2\le (s-1)^2$. Crossing the lower boundary only decreases
the cost after rescaling. The writer `curve.py` proves the three
polynomial inequalities, `martingale.py` derives the quotient and
remainder cases and applies them to actual scaled widths.

## Turning local widths into a word

For a fixed test, start the root interval at zero. Assign its two children
disjoint integer intervals next to each other starting at the same left
endpoint. Repeat along each path. The widths fit by the preceding inequality.
There is never a requirement that all nodes of a level can be stored.
`packing.py` proves by bounded induction that every word has a path and
that for a fixed point and test two paths whose intervals contain it
must spell the same word. It uses two tapes for the prefix and left
endpoint. The weight graph is supplied at each visited node.

Call a terminal interval heavy if its width is at least $p_1F(0)$.
Every heavy interval contains a multiple $i\cdot p_1F(0)$ with $i<P$,
by division of its left endpoint with remainder. For a test $t$ this
gives the label $tP+i<B$. A label determines its test and point and
therefore the word. If every word had a heavy test, this would violate
the small collision theorem from `tiny.py`. The same tape frame
supplies that theorem. No stronger pigeonhole assumption is used.

The resulting word has width below $p_1 F(0)$ for every test.
Since $F(v)\ge F(0)$ and the scale entries increase, its terminal
phase is strictly below $A\tau=m(s+2)$. This is exactly the claimed
inequality. The word can depend on the entire test family.

## Verification boundary

The checker accepts `predict.lk` in 390,821 primitive inferences with
32 bounded inductions. It includes the path, interval, polynomial and
division arguments. It refers to no previous files or named lemmas.
The free predicate is the family of prediction bits. The certificate
alone makes no assertion about the infinitude of primes.

## Discharging the budget hypotheses

The stronger certificate `avoid.lk` includes the preceding proof. Its
parameters are one tape frame and a single doubling tape of length $L$
ending in $Q>1$. Write $d=u+1$, $s=b+1$, $A=2s^2$, $m=dA$,
$J=m+d(s+1)$. Assume
$$
                J+2m+2\le L .
$$
The numbers $K$ and $N$ are supplied by reading entries $u$ and $m$
from the doubling tape. They are at most $Q$. Thus $K=2^u$ and $N=2^m$.
The conclusion is
$$
  \exists x<N\ \forall t<K\ \exists k<Q\quad
  \operatorname{Agreements}(t,m,x,k)\ \land\ 2s k<m(s+2).
$$

The writer proves the laws of the doubling tape by bounded induction.
These include the product law at any indices whose sum is in range.
Take $C=Q$. The stride is read from the tape at $d(A-1)$, the hole
count at $m-1$. Their product and order identities discharge the size
conditions. The bound $A\le m<N$ gives $F(0)<4N^2$, so the root width
is strictly below the entry at $J+2m+2$. Both smaller tapes used by
the raw proof are restrictions of the supplied tape. All this is
replayed in 439,356 primitive inferences with 41 bounded inductions.
The goal reconstructor in `audit.py` spells out both agreement tapes
and their bit rule independently of the writer.
