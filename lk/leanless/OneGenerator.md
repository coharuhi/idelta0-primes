# One generator can suffice

This is a mathematical route to the averaging hypothesis in [TwoShears.md](TwoShears.md). It replaces the **whole inner generator** of §§3–6 of the draft by an elementary simultaneous choice argument. The outer decoder and the missed-update lemma remain. Only pieces of the construction have literal LK proofs so far. The arithmetic scales below are for a new proof of doubling and differ from the scales in the existing certificate.

## 1. The only seed estimate we need

Write $H$ for the bit length of an auxiliary number large enough for the input. As in §1 of the draft we may take $H$ infinite in an arbitrary model where the statement fails, by compactness, or pad past a fixed standard cutoff. We can store a fixed multiple of $H$ bits. Let $H\le q<4H$ be a power of four, with $q\ge65536$.

Let $F$ be any bounded test of $t\le H^{1/32}$ bits. On this cube use XOR. We want a short list $S$ of length $M$, with repeats allowed, such that the averages
$$
                 F_S(x)=\frac1M\sum_{e<M} F(S_e+x)
$$
differ by at most $q^{-48}$ at any two translates $x,y$. The score of $F$ is $F_S(0)$ for the least successful description of $S$. We give each test its **own** description. No estimate of the true density, even on this smaller cube, will be required.

Here is why this suffices. For three tests $F,G,J$, choose their lists $S,T,U$. Average
$$
      F(x)-\tfrac12G(x)-\tfrac12 J(x)
$$
at $x=S_e+T_f+U_g+m(a)$ over the product of the three lists and all masks $m(a)$ inserting $w=O(\log q)$ arbitrary bits at any specified $w$ positions. In the first term do the $e$ sum first. Its value for any fixed $f,g,a$ is within $q^{-48}$ of the score of $F$. For the other two terms do the $f$ or $g$ sum first. The whole average is within $2q^{-48}$ of the same combination of the three scores. These are all short sums.

Thus if the score combination has magnitude greater than $q^{-44}$, some fixing of $e,f,g$ gives a masked average of magnitude greater than $q^{-44}/2$. On the specified positions the masked inputs range over the entire $w$-cube, and every other bit is fixed. This is precisely the predictor implication used in §6.1 of the draft. There is no need to estimate the averages on **all** subintervals of a seed.

## 2. A betting lemma

Set $r=\lfloor H^{1/8}\rfloor$, $m=2r^3$. For large $H$, $r>1$. Given a uniformly bounded family of at most $2^{r-1}$ predictions of $m$ bits, there is a word $z$ whose excess of agreements over disagreements is less than $2m/r$ against each prediction. Here and below a family is specified by a bounded formula with parameters.

For one fixed prediction give a prefix of length $i$ with $a$ agreements the integer weight
$$
        (2r)^{m-i}(r+1)^a(r-1)^{i-a}.
$$
The child weights sum to the parent weight. Start with the integer interval of length $(2r)^m$ beginning at zero and cut off the two child intervals in the order of the next digit. Every $m$-bit word has an interval and two distinct words have disjoint intervals. Only a **single path** is stored. The needed powers and the path use $O(m^2\log H)=o(H)$ bits, with explicit term bounds from the available binary powers. This gives existence, uniqueness and disjointness by bounded induction.

Write $d=2a-m$. If $d\ge 2m/r$, the terminal width divided by $r^m$ is
$$
   (1-r^{-2})^{m-a}(1+r^{-1})^d\ge 2^r.
$$
Indeed $(1+1/r)^r\ge2$. Also $(1-r^{-2})^{\lfloor r^2/2\rfloor}\ge 1/2$ by Bernoulli's inequality. There are at most $r^3$ paired factors, covered by $3r$ blocks of length $\lfloor r^2/2\rfloor$. The remaining $d$ factors supply at least $4r$ doublings. The inequalities follow by multiplication after clearing denominators. Every exponent used in this estimate has an available code.

A terminal interval this wide contains a multiple of $2^r r^m$ with index below $2^{m-r}$. Give the prediction and this index as a label. If every word were bad, there would be a total collision-free relation from $2^m$ words to $2^{m-1}$ labels. The small-domain form of the pigeonhole principle applies since $(m+3)^2\le H$. It has a direct binary-tree proof, as in `wphp_size.lk`. This reasoning never uses the unbounded doubling theorem. Predictions may be padded by dummy predictions when convenient.

The earlier primitive certificate [Prediction.md](Prediction.md) uses a piecewise quadratic weight for a different clock budget. The integral product weight here is simpler because the new scales allow a little extra tape space.

## 3. Simultaneous pair selection

Suppose a row has $m$ pairs of nonnegative integers $(a_i,b_i)$ with $|a_i-b_i|\le W$. For $W>0$, set $p_i=W+a_i-b_i\in[0,2W]$. For every $v<2W$ use the prediction whose $i$th bit says $v<p_i$, and also use its complement. Do this for all rows. Assume the total number of predictions is at most $2^{r-1}$.

Use the betting lemma once. Select the first entry on word bit one and the second on zero. At each position the sum over thresholds of agreement signs is twice the selected value minus twice the discarded value. Summing the two-sided bounds gives
$$
 \left|\sum_i\mathrm{selected}_i-\tfrac12\sum_i(a_i+b_i)\right|
                   \le mW/r.
$$
For $W=0$ any choice works. Crucially the same word works for all rows. This step uses the initial-segment argument of [Thinning.md](Thinning.md).

## 4. Flattening translations

Suppose a function $g$ on the $t$-cube has integer values from $0$ to $M$ and oscillation at most $W\le M$. We can choose $m$ translates $s_i$ for which $\sum_{i<m}g(x+s_i)$ has oscillation at most $2tmW/r$.

Begin with all $s_i=0$. After $j$ steps the difference of the sums at inputs differing only in the first $j$ bits is at most $2jmW/r$. At the next step make one row for each $x$, with pairs
$$
                    g(x+s_i),\quad g(x+s_i+e_j).
$$
Choose one common word as in §3 and update the $s_i$ accordingly. For $x,y$ differing only in the first $j+1$ bits, the two old sums at $x,x+e_j$ can be paired with the old sums at $y,y+e_j$ so that each matched pair differs only in the first $j$ bits. Reverse the second pair if needed. The two half-sums therefore differ by at most the old bound. The two selection errors add at most $2mW/r$. This proves the assertion by bounded induction on $j$. For clarity, $e_j$ here is a unit coordinate vector, and at this stage the first $j$ coordinates are numbered $0$ through $j-1$.

Take $K=1024$, $M=m^K$. Starting at $g=F$, apply the preceding operation $K$ times. At stage $i$, $g$ counts successes on all $m^i$ tuples of selected shifts applied to the input. One new list gives the next count by separating the last digit of the tuple index. With unnormalized counts the oscillation can be rounded down to its largest attained integer difference at each stage. The normalized final oscillation is bounded by
$$
                     (2t/r)^K \le H^{-64}<q^{-48}.
$$
For large $H$ one has $2t/r\le H^{-1/16}$. The maximum number of predictions is $4M 2^t\le2^{r-1}$, since $\log M=O(\log H)$ and $t\le H^{1/32}$. Finally $M\le H^{512}$. These generous bounds keep the estimates elementary.

A description stores $K$ lists, each of $m$ strings of $t$ bits. This is $Kmt=o(H)$ bits. A list entry is recovered from the corresponding digit of the tuple index. The sampled shift is the XOR of those entries. Thus a single bounded formula using a short prefix counter defines the final count. There is no code containing every tuple or every group element. Bounded induction can form the lists. Equivalently, $K$ is standard and the step can be used a fixed number of times with cuts. All sums so far, including the products used in §1, are over lengths polynomial in $H$.

## 5. The outer step, with concrete asymptotic parameters

Take one bounded predicate $\mathcal A$ on $N\le C H$ bits. Numerical parameters of fixed total bit length $O(H)$ can be included as high bits. We recall the outer argument to make the dependencies explicit. Arithmetic on the binary fields and short iterations use §1 of the [draft](../../idelta0-primes-proof.md). These steps are not reproved in the new certificates.

Let $b=C' H$ where $C'$ is a sufficiently large standard integer specified by the advice bound below, $D=2^b$. A message is a formula giving $b+1$ words of $b$ bits each. Encode their bits by the interpolation polynomial $F$ of individual degree below $s=\lceil H^{3/4}\rceil$ on the $s\times s\times s$ grid, assigning zero to unused points. Indeed $s^3>b(b+1)$ for large $H$. Use a binary field of size $p=2^v$ where $v$ is the least power of two at least $120\log_2 q$, so $q^{120}\le p<q^{240}$. A function bit on $w=4v$ input bits is given by the low bit of $uF(x)$ for $x$ a triple and $u$ a field element. Its sign is denoted by $h(x,u)$, with positive sign for bit zero.

Individual evaluations are available by three successive one-variable interpolations. The product and sum indices have length $s$ and the field elements have $O(\log H)$ bits. A quadratic curve restriction has degree at most $d_0=6(s-1)$ and its coefficient vector needs $O(s\log H)$ bits. Multiplying it by a linear or quadratic factor and summing such vectors are short iterations, with states shorter than $H^{7/8}$ bits for large $H$. This is the construction by successive interpolation from §5.1 of the draft, with three variables.

For each of the $N$ output bits use a set $S_j$ of $w$ distinct positions in a seed of length $t\le H^{1/32}$. Use the graphs, for $0\le x<w$, of the integer polynomials of degree at most 63 whose coefficients are the base-$B$ digits of $j$, with $B=\lceil(CH+1)^{1/64}\rceil$. The graph lies in a rectangle of size at most $64Bw^{64}$, small enough for the asserted bound. Two graphs have at most 63 common positions, by the integer root bound (63 fixed peeling steps suffice). The sets are ordered by the evaluation argument. Apply the function bit to each designated restriction of the seed, producing a prefix of any desired length. Define the node with $j$ free bits and fixed remaining suffix $\sigma$ to be the §1 score of testing the resulting generated prefix followed by $\sigma$. Leaves are exact since then the test is constant.

Assume the parent average differs from the average of its children by more than $q^{-44}$. Apply §1 to those three tests, with the current design set as mask positions. After fixing the other seed bits, record the truth table of each preceding output on the at most 63 overlap bits it uses. This costs at most $N2^{63}$ bits. Given the current input an evaluator supplied these tables can query $\mathcal A$ at the two alternatives, giving bits $A_0,A_1$. The difference of the parent and the two-child mean on that input is $h(x,u)(A_0-A_1)/2$. Thus choosing one overall sign gives a predictor $g(x,u)$ in $\{-1,0,1\}$ with
$$
                       \mathop{\rm av}_{x,u} g(x,u)h(x,u)>q^{-44}.
$$
The predictor uses the tables, output index, suffix and sign. It needs no further bits of the message or of the outside fixing. The total including the anchor data below is less than $b$ bits, for example when $C'=2^{68}(C+1)$. Choose this constant *before* constructing the message. The large constant has no effect on the asymptotic exponents above.

### Recovering all entries from that predictor

Here is the argument of §5.2 of the draft at these sizes. For a requested grid point $y$ use a quadratic curve $C(t)=y+tA+t^2B'$ with $A=z-y-B'$. The anchor information is $(z,B',F(z))$, the same for every request. Among coded polynomials $Q$ of degree at most $d_0$ look for a unique one agreeing with $F(z)$ at one and having score at least $\delta=q^{-44}/4$ on $(t\ne 0,u)$ against $g(C(t),u)$. The sign used for $Q$ is the low-bit sign of $uQ(t)$. Return its value at zero when that value is a bit. Use zero as default.

For each fixed $y$ the following two errors have total probability at most
$$
                 \frac{8+2d_0}{(p-1)\delta^2}.
$$

* The true restriction fails the score test. At two different nonzero arguments the curve values are independent and uniform when $A,B'$ range uniformly, by the nonzero two-by-two determinant. Averaging the squared deviation of the score from its mean gives at most $1/(p-1)$. The gap to the threshold exceeds $\delta$.
* A competitor agrees with the true restriction at one. First fix the curve and consider the $a$ nonzero arguments at which some distinct high scorer agrees. At each such argument select the least such competitor. Each occurs at most $d_0$ times by the root bound. Two distinct competitor sign vectors have inner product at most $d_0/(p-1)$, since at a disagreement the signs cancel over $u$. If $a>0$, Cauchy's inequality for the mean of the selected sign vectors gives $\delta^2\le d_0/a+d_0/(p-1)$. Hence $a\le2d_0/\delta^2$. Scaling the curve parameter by a nonzero factor preserves the score test and permutes the curve parameters $A,B'$. Therefore the fraction at one is bounded by the mean fraction over all nonzero arguments.

These arguments use exact short sums over points and curve parameters. No sum over all polynomial codes is needed. Passing from $(A,B')$ to $(z,B')$ is a bijection for each $y$. Summing the error bounds over $b(b+1)$ requests gives less than one for sufficiently large $H$. A single anchor choice recovers the entire message.

### Choosing the message without a code for it

With the evaluator and anchor procedure fixed we have a total bounded decoder $E(c,i)<D$ on advice $c<D$ and word indices $i\le b$. By the update lemma of §4 of the draft there are $c,i,v'$ such that replacing entry $i$ of the decoder row at $c$ by $v'$ gives no decoder row. For completeness, if every update were possible, the decoder rows could serve as transcripts of $b$ binary decisions. Store an initial state in position zero, and record transition $u\mapsto E(u,\text{next bit})$ by changing each next unused position. Bounded induction proves totality and uniqueness of the final state $T(u,\sigma)$ on each path. Any two states can be paired as successors of one state by two updates. Bounded induction up a binary tree then gives a state realizing any fixed bounded output rule on the $b$-bit paths. Use the rule $x\mapsto (T(x,x)+1)\bmod D$ and evaluate at its representing state. This is impossible.

Use a missed update as the formula for the message. The predictor decoder was defined independently of that formula. It evaluates $\mathcal A$ on the supplied tables. A failed tree identity would recover every word and contradict the choice of message. Thus the score formula is the required uniform tree of one-step error $q^{-44}$. Its denominator $M$ is fixed. The least successful list description can vary between nodes.

## What this changes

The order of construction is now
1. Prove simultaneous binary selection for short descriptions.
2. Use a short product of lists to flatten the translates of **one** seed test at a time.
3. Build the decoder and choose one missed update.
4. Evaluate the generated prefix test with the list score.

The hard-message argument occurs once. The seed estimate is used only via the three-score comparison of §1. The proof does not require the exact wide summation theorem. To obtain an actual primitive proof by this route one still needs the concrete list construction, the revised numerical budget, the one-pass integration and the final two-shear argument. None of the 32 old wide calls is removed by a handwritten substitution alone.
