# Weighted simultaneous sampling

The proof file `paired.lk` is in the original one-sided LK format. All its
545,838 inferences and 63 bounded inductions are literal. The binary relation
$R$ is free. The companion `audit.py` builds the target from the definitions
below and checks the derivation against it. The two-sided estimate is the
part of the proposed replacement for the wide averages that has reached
this point.

## Exact statement

Take the same tape frame, clock and numerical hypotheses as
[`avoid.lk`](Prediction.md#discharging-the-budget-hypotheses). Also assume
$N<Q$. In particular the clock ends at $Q$, its entry at $u$ is $K$,
and its entry at $m$ is $N$. Put $s=b+1$, $d=u+1$, $m=2ds^2$,
$C=m(s+2)$. There is one word $x<N$ with the following property.

Take any two intervals of test indices $[t,t+k)$ and $[v,v+k)$ inside
$[K]$, with $k>0$ and $Ck<Q$. Suppose that for each position $i<m$
the two columns have complementary initial segment lengths. In symbols
there are $p,q\le k$ with $p+q=k$ and
$$
 \forall w<k\quad
  (R(t+w,i)\leftrightarrow w<p)
  \land (R(v+w,i)\leftrightarrow w<q).
$$
The values $p,q$ may depend on $i$. There is a score $a<Q$ with a
two-tape history ending at $(x,a)$ and
$$
  2s a\le Ck,\qquad 2s(km)\le 2s a+Ck.
$$
Thus the absolute discrepancy $|2a-mk|$ is at most $2mk/s$.

The history starts at $(0,0)$. A row with current values $(X,A)$
and next values $(Y,Z)$ has $Y=2X$ or $Y=2X+1$, and $Z\ge A$.
For every $p\le k$ describing the first column as above, the row must satisfy
$$
  Y=2X+1\implies Z=A+p,\qquad
  Y=2X\implies Z+p=A+k.
$$
Each tape has a numerical bound given by the frame. The four values
on a row are strictly below $Q$. This states the sums through a local
recurrence. It does not use a sum rule.

## Proof

Use `avoid.lk` for the whole family of bits $R$. Fix the resulting $x$.
For a single bit test there is a prefix and agreement history ending at
$x$. Its final score $z$ satisfies $2sz<C$.

At first work with every interval $[t,t+k)$ in the size range, including
ones with arbitrary columns. At a row with no initial segment description
the conditional payoff constraint is vacuous. This makes the following
induction on $j\le k$ uniform.

* At width zero, use a test at $t$ to recover the prefix bits and
  construct the constant score zero.
* Append test $t+j$ to the first $j$ tests. Add its agreement history
  to the old history. A threshold $p$ for the extended column has two
  possible forms. If $p\le j$, its old threshold was $p$ and the new
  test bit is zero. If $p=j+1$, its old threshold was $j$ and the new
  bit is one. The two possible word bits give the four local equations
  proved in `row_step`.
* The prefix tapes need not have been chosen together. Two histories
  ending at the same word have the same last digit and the same previous
  prefix by uniqueness of division by two. An induction on their common
  length constructs the added history. Nondecreasing scores ensure that
  a bound on the final sum also bounds all prefix sums.

The inductive upper estimate is $2s a_j\le Cj$. The sum of the next
two final scores is below $Q$ by $Ck<Q$. This closes the induction and
gives `weighted.lk`.

For complementary columns the two resulting scores add to $mk$.
Again compare histories backwards from their common word. At a one
bit their increments sum to $p+q=k$. At a zero bit they sum to
$2k-(p+q)=k$. This identity is proved in `paired.py` by a further
bounded induction. The upper estimate for the second score gives
the lower estimate for the first.

## Use for the wide interval averages

For each of at most $n^3$ rows suppose position $i$ has two options
$A_i,B_i$ in a common interval of width $W$. Their absolute values can
be much larger than $W$. Put $k=2W$ and specify the two thresholds by
$$
 p_i+B_i=W+A_i,\qquad q_i+A_i=W+B_i.
$$
They lie in $[0,k]$ and add to $k$. Reserve consecutive blocks of
$2k$ indices per row. Define the bit at offset $w$ in its first block
by $w+B_i<W+A_i$ and reverse $A_i,B_i$ in its second block.
A width-zero family is already constant. If widths differ by row it
also suffices to take the maximum width for the whole family.
No table of the rows is required.

Choose $A_i$ on a one bit of $x$ and $B_i$ on a zero bit. The score
increment is precisely $W$ plus the selected value minus the discarded
one. The discrepancy estimate implies
$$
 \left|\frac{\sum_i\mathrm{selected}_i}{m}
       -\frac{\sum_i(A_i+B_i)}{2m}\right|\le W/s .
$$
The joint product construction takes $s=d=r$, so that $m=2r^3$.
The earlier sign-completion calculation also works at other parameter choices.

## Later certificates

The passage from complementary thresholds to actual pairs is made in
`choices.lk`. The two total histories and their exact relation to the score
are in `means.lk`. The clock budget, numerical bounds and original four rank
assumptions are handled by `sampling.lk`, `factor.lk` and `frame_sample.lk`.
The last of these has 1,755,619 inferences and 150 bounded inductions.
See [the full parameter choices and use of the theorem](FlatAverages.md)
for the remaining specialization to the actual lists of shifts.
