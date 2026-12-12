# A proposed proof of unbounded primes in bounded induction

Research draft, 12 December 2026

**Status.** This is a proposed solution to an open problem. It has not been independently checked or verified in a proof assistant. The proof makes a stronger claim about the weak pigeonhole principle, so a mistake could have consequences well before the application to primes. I give the details needed to try to find such a mistake.

## Claim and proof map

Write $[m]=\{0,\ldots,m-1\}$. A bounded formula is a formula of the language of $I\Delta_0$ with bounded quantifiers and may have parameters of arbitrary size. Results about such formulas are schemas, one statement for each fixed choice of formulas.

**Proposed theorem.** For each fixed bounded formula, $I\Delta_0$ proves that it defines no injection $[2X]\to[X]$ for $X>0$. In fact, for any fixed positive integers $a,C$ and all sufficiently large $X$, put $H=\lfloor\log_2 X\rfloor$. For $m,b\le X^C$, if the formula defines an injection $[m]\to[b]$, then
$$
                         m\le (1+H^{-a})b. \tag{A}
$$

**Application.** By the argument of Paris, Wilkie and Woods [1, Theorem 11], a prime gap on $(X,X^{11}]$ for infinite $X$ would produce a bounded-definable injection of $9XH$ objects into $8XH$ slots. Section 1.2 gives the construction. Thus the proposed theorem would give
$$
            I\Delta_0\vdash \forall X\,\exists p>X\ \operatorname{Prime}(p).
$$
The argument uses the coding methods of [1] and its compression from a prime gap. It does not invoke its conditional pigeonhole theorem at full length. No assumption of the form “$X^{g(X)}$ exists” with unbounded $g$ is made.

### Where a proof could fail

* Sections 1–3 give the prime-gap reduction, the small computations we can use, a rule for fixing bits and two designs for a generator. Starting from exact averages on $O(\log H)$ bits, the first design reaches $H^{1/3}$ bits, and the second reaches $O(H)$ bits.
* Sections 4–6 aim to get additive estimates for **arbitrary bounded predicates on $O(H)$ bits**. A Nisan–Wigderson generator [3] uses a message of order $H^2$ bits. No such string is assumed to exist. Instead we test just the changes of one word in the outputs of a fixed decoder. If all these tests fail, local list decoding makes the decoder closed under those changes. Section 4 shows that this closure contradicts bounded induction. Section 6.3 spells out the order in which the formulas are constructed.
* Additive errors alone do not control the number of points of a sparse set. Sections 7–8 build a list of mixing translations using $O(\log H)$ random bits. The large-cube proof uses induction on descriptions of tests, with no quantified table of a large function. The label graph in Section 8.2 is much smaller.
* Section 9 uses these translations to construct a relative estimate for disjoint unions. In particular Section 9.3 must prove the existence of the chosen hash level without assuming that a linear image has small cardinality. Section 10 applies the relative estimate twice to the same set, partitioned in two different orders.
* The four points I would check first are the two uses of the averaging tree in Section 6, the single decoder in Sections 5–6, the induction over test descriptions in Section 8.5, and the induction establishing the first successful level in Section 9.3.

The original motive was to understand whether the maps coming from a sieve could be iterated cheaply. This approach bypasses their iteration. It is inspired by the coding arguments of Paris, Wilkie and Woods, Atserias's bounds [2], and Jeřábek's work on hardness and approximate counting [4,5,8]. The cited works do not establish the proposed new steps here.

## 1. Sizes, witnesses and basic operations

Work in any model of $I\Delta_0$ with $X$ infinite. Compactness gives the stated standard thresholds. All exponents on $H$ used in estimates are fixed. Rational power comparisons can be expressed by clearing denominators of exponents. With fixed $\beta<1$ all $O(H^\beta)$-bit codes exist below $X$, and $O(H)$-bit codes exist below a fixed power of $X$.

We use the following consequences of the short iteration and summation results of Paris, Wilkie and Woods [1, Theorems 9 and 10].

* One may iterate a bounded transition on states of at most $O(H^\beta)$ bits for $H^{O(1)}$ steps for any fixed $\beta<1$. Increase $\beta$ slightly to absorb fixed factors. The formula giving the state at a chosen time is bounded and uniform. A code for the whole history is not required.
* One may take sums of $H^{O(1)}$ bounded-definable integers bounded by $X^{O(1)}$. Recurrences, reindexing rectangular double sums of these lengths and ordinary inequalities for the sums follow by bounded induction. For example, to commute two sums, induct on the first upper endpoint, using termwise addition in the second sum. To reindex a short sum by an explicit bijection, insert the indicator of its graph in a double sum and evaluate the singleton fibers in the two orders. The finite Cauchy inequality follows by expanding the double sum of squares $(u_i v_j-u_j v_i)^2$. Signed sums use differences, and rational averages use common denominators with bounds specified in each application.
* A tuple whose total bit length is $O(H^\beta)$ can be built by bounded induction from individually specified entries. This applies also to choosing least witnesses in bounded sets. We shall use binary strings, binary matrices and arithmetic in $\mathbb{F}_2$ with these bounds.

### 1.1. Why the short operations are available

For clarity, here are the coding arguments for the two operations, following [1]. For iteration, increase $\beta$ a little within $(0,1)$ to bound the state width by $H^\beta$. Put $h=\lfloor H^{(1-\beta)/2}\rfloor$. Recording $h+1$ successive states fits below $H$ bits, so induction gives a computation through $h$ steps with a bounded definition. This is uniform in the starting time and state. If computation through $h^i$ steps is available, record the states at the boundaries of at most $h$ blocks of length $h^i$, allowing the last block to be shorter. Check consecutive states using the formula for a block, with the appropriate starting time. Bounded induction constructs the boundary record and proves uniqueness by the block formula. The recurrence follows within a block and at its endpoint. This gives a definition through $h^{i+1}$ steps. Take a fixed standard number of these constructions to reach the required polynomial length. One can give out-of-range transitions a default value.

For sums of a polynomial number of one-bit entries, the partial sum itself has $O(\log H)$ bits, so iteration applies. For a sum of $N\le H^{O(1)}$ longer entries of at most $b=O(H)$ bits, compute the sum $s_j$ of their $j$th bits by this first procedure. Starting at $c_0=0$ put
$$
        a_j=(c_j+s_j)\bmod 2,\qquad
        c_{j+1}=\lfloor(c_j+s_j)/2\rfloor.
$$
The carry is at most $N$, so one can find any requested digit by short iteration. Pack the $b$ digits by induction and append the last carry at the high end. To verify the sum recurrence, use the same formula on prefixes of the list. At each bit position $j$, the number given by the bottom $j$ digits plus $2^j c_j$ increases on adding an entry by exactly its bottom $j$ bits, viewed as an integer. This holds by induction on $j$ because the transition to $j+1$ adds $2^j s_j$ to the first number. Taking $j=b$ proves the assertion. This proof includes summands of full bit length even though iterating an arbitrary transition on states of that length has not been justified.

### 1.2. The compression from a prime gap

Here is a version of [1, Theorem 11] with the last case expressed by a progression rank. Write $a$ for an infinite element, $H_a=\lfloor\log_2 a\rfloor$, and assume that there is no prime in $(a,a^{11}]$. In this subsection bit bounds for factoring an integer $y$ are relative to $y$ itself.

Use the nondecreasing list of prime factors of $y$, with repetition. To justify its code, concatenate the binary representations of the factors without leading zeros and use a second bit string marking the start of each factor. Let $s(y)$ be the total width of the first string. We have
$$
                    y\le 2^{s(y)}\le y^2 .
$$
Here are details avoiding a long product in the definition. Check that the blocks form a nondecreasing list of primes at most $y$ with no leading zeros. Check also, for every prime $p\le y$, that the number of occurrences is the largest $k$ with $p^k\mid y$. These are bounded tests. Occurrences are counted by the short sum over positions, using $a$ as size parameter for all $1\le y\le a^{11}$. For the valuation, powers are bounded by $y$ and one can use the bounded graph of exponentiation as in [1,10]. The empty string represents one.

Existence with the displayed bound follows by bounded induction on $y$. For $y>1$ take the least prime divisor $p$ and prepend its digits to the list for $y/p$. Valuations other than that of $p$ are unchanged by Euclid's lemma, and the valuation of $p$ increases by one. Euclid's lemma uses only the bounded Bézout identity, obtainable by induction on the smaller input using division with remainder. For $A\ge B>0$ the coefficients of $A,B$ can be bounded in absolute value by $B,A$ respectively. If $A=qB+r$ with $r>0$, coefficients $x,y$ for $B,r$ give $y,x-qy$ for $A,B$, with bounds $B,r+qB$. For $r=0$ take $0,1$. The width $l$ of the new block has $p\le 2^l\le p^2$, proving both inequalities and giving room for both strings and their length below a fixed power of $y+1$. The ordered list is unique since the start and end ranks of each run are determined by the previous runs and its multiplicity. More explicitly, at the first differing block the smaller factor would occur more often in that list, and a proper extension would also increase some multiplicity. The comparison can be made by bounded least search and short ranks of marked positions. Thus a slot of the first string specifies a triple $(p,k,h)$, the prime, its occurrence number starting at one, and the bit offset in that occurrence. Conversely every such triple with $k\ge 1$, $p^k\mid y$ and a valid offset specifies one slot.

Put $y_i=a^{10}+i$ for $1\le i\le a$. For each prime $p$ occurring in at least one $y_i$ let $j_p$ be the least index at which its valuation is maximal. This is a bounded search. All these primes are at most $a$. Give each $i$ a block of $9H_a$ input slots.

* If $i=j_p$ for some $p$, send the whole block to a block indexed by the least such $p$. Reserve one block for 2 and one for each odd number through $a$. These images are disjoint by the definition of $j_p$.
* Otherwise use the first $9H_a$ slots of the factor string of $y_i$, which has width at least $10H_a$. For the resulting triple $(p,k,h)$ put $u=p^k$. Both $i$ and $j_p$ lie in the same progression modulo $u$, so $u\le a-1$. Let $r$ be the one-based rank of $i$ in that progression within $[1,a]$ after deleting $j_p$. Its formula is

  $$
             r=1+\lfloor(i-1)/u\rfloor-\mathbf{1}_{j_p<i}.
  $$

  There are at most $1+\lfloor(a-1)/u\rfloor$ terms before deletion, so $1\le d=ur\le a-1$. In a separate collection of blocks indexed by $1\le d\le a$ of width $2H_a+1$, use the slot for $(p,k,h)$ in the factor string of $d$. It exists since $p^k\mid d$, and $s(d)\le 2H_a+1$. From the output recover the triple, then $u,r$ and the index $i$ by its rank in the known progression with $j_p$ omitted. This recovers the original slot as well.

The total target length is at most
$$
         (1+\lceil a/2\rceil)9H_a+a(2H_a+1)<8aH_a .
$$
Thus the gap gives a bounded-definable injection $[9aH_a]\to[8aH_a]$. No sum over all primes, or over the interval of $a$ integers, was taken.

For every infinite $y\le H^{O(1)}$ we may already deduce a prime $y<p\le y^{11}$. Otherwise take $a=y$ in this construction and sum the indicator of the injection's graph in both orders. The row sums are one and the column sums at most one, a contradiction. Both dimensions are now polynomial in $H$. This is how we obtain small primes below, choosing the least in each indicated interval. At $a=X$ the two dimensions are too large for this argument. The rest of the proof addresses that case.

## 2. Averages over part of a seed

Write $L=\lceil\log_2 H\rceil$. For a fixed bounded predicate $U$ on $t$ bits, an averaging tree of error $\eta$ means a bounded formula with rational values $P_i(z)$ for $0\le i\le t$ and suffixes $z$ of length $t-i$, satisfying
$$
   P_0(z)=\mathbf{1}_U(z),\qquad
   \left|P_i(z)-\frac{P_{i-1}(0z)+P_{i-1}(1z)}2\right|\le\eta\quad(i>0).
   \tag{1}
$$
The values are in $[0,1]$ with a common denominator of size $H^{O(1)}$. We call $P_t(\emptyset)$ the root. When $t=O(L)$, every node can be obtained exactly by short summation over the free bits, with common denominator $2^t$. We will construct such trees at two larger lengths. The following observation is what connects them.

Let $F$ be the linear combination of three indicators with coefficients $1,-1/2,-1/2$, and $R_i$ the same combination of three trees of error $\eta$ for these indicators. Their denominators may be different, since the product of three denominators still has polynomial size. Let $S$ be any specified set of $w=O(L)$ seed positions. Let $m(a)$ be the mask of length $t$ inserting the bits of $a\in\{0,1\}^w$ in those positions, zero elsewhere. Write $\oplus$ for exclusive-or. Then
$$
  |R_t(\emptyset)|>\delta+2t\eta
  \quad\Longrightarrow\quad
  \exists r\in\{0,1\}^t\quad
  \left|2^{-w}\sum_a F(r\oplus m(a))\right|>\delta . \tag{2}
$$
To prove this, average $R_i(z\oplus m(a)_{>i})$ over $a$, with the subscript denoting the last $t-i$ bits. These are exact short averages of formula values. Each mask merely exchanges the two children when its $i$th bit is one, so the resulting tree has error at most $2\eta$. The root is unchanged. If all its leaves had absolute value at most $\delta$, bounded induction on $i$ would give the bound $\delta+2i\eta$ at every node at level $i$. This proves (2). In the concluding average the bits outside $S$ are fixed and those inside run over their whole cube by a short bijection. No average over all the outside fixings is required.

## 3. Two designs for the generator

Let $w$ be an integer with $L\le w\le K L$ for a fixed positive integer $K$. A design consists of $n$ ordered sets $S_j$ of $w$ positions in a seed of length $t$. Write $e$ for a strict upper bound on the intersection sizes of different sets. The two designs have different tradeoffs. In both of them the required table space $n2^e$ will be $O(H)$.

**First pass.** For $1\le n\le H^{1/3}$ we can use
$$
                  e=\lfloor L/4\rfloor,\qquad t=O_K(L),
                  \qquad n2^e\le H^{2/3}. \tag{3}
$$
Put $Q=2^{8(K+2)}$, a standard constant, and $t=wQ$. Take graphs of words in $[Q]^w$ in the rectangle $[w]\times[Q]$, ordered by the first coordinate. Choose the words successively to have fewer than $e$ agreements with every previous word. For a fixed previous word, at most $2^w Q^{w-e}$ candidates have $e$ or more agreements. Sum over the masks of size $e$ specifying coordinates of agreement. Each such mask permits exactly $Q^{w-e}$ words, by filling the remaining places in order. All these counts are short sums since $Q^w=H^{O_K(1)}$ in the sense of an upper bound. The fraction forbidden by the previous words is at most $n2^w Q^{-e}<1$, since $e\ge L/5$ for large $H$. A list of all $n$ words takes $O_K(H^{1/3}L)$ bits. Bounded induction gives a list, and we take the least suitable list. Finally $n2^e\le H^{1/3}(2H)^{1/4}<H^{2/3}$.

**Second pass.** For $1\le n\le CH$, with $C$ fixed, we can use
$$
                    e=48,\qquad t\le H^{1/3},\qquad
                    n2^e\le 2^{48}CH . \tag{4}
$$
Choose a prime $q$ above $\lceil H^{1/40}\rceil$ and at most $\lceil H^{1/40}\rceil^{11}$ by Section 1. We have $q\ge w$ and $q^{48}\ge n$ for large $H$. Index $n$ different polynomials of degree less than $48$ over $\mathbb{F}_q$ by base-$q$ digits. For each polynomial take its graph on the first $w$ field elements, in that order. The seed length is $t=wq\le H^{1/3}$ because $11/40<1/3$. The intersection bound follows by the polynomial root bound, here for fixed degree. A requested position is computed from its two indices. There is no need to pack the entire design.

The first pass starts with exact seed averages. It will give (1) on at most $H^{1/3}$ bits, at any fixed inverse-polynomial error. The second pass will use this result on its seed to reach $CH$ bits. In particular these are two applications of a fixed construction, with no induction on formulas or on a variable number of passes.

## 4. A decoder cannot support every one-word change

Take $b\ge1$ with $b=O(H)$, put $B=2^b$, and let $D(c,i)<B$ be any fixed total bounded-definable function for $c<B$ and $0\le i\le b$. Think of $c$ as a description of a row of $b+1$ words, each of $b$ bits. Only the function for individual entries is available.

**Update lemma.** There exist $c<B$, $i\le b$ and $w<B$ such that no $c'<B$ satisfies
$$
          D(c',i)=w,\qquad
          D(c',j)=D(c,j)\quad(0\le j\le b,\ j\ne i). \tag{5}
$$
This uses no pigeonhole principle at $B$.

Suppose every update were possible. For a starting word $u<B$ and a path $\sigma$ of $j\le b$ bits, consider the computation with word $u$ at time zero and next word $D(v,\sigma_t)$ at step $t$ when the current word is $v$. Define its output $T_j(u,\sigma)$ via a witness $c<B$ with
$$
             D(c,0)=u,\qquad
             D(c,t+1)=D(D(c,t),\sigma_t)\quad(t<j).
$$
A witness exists by bounded induction on $j$ for prefixes of the given path. Set entry zero first and then change the next unused entry. Two witnesses agree up to time $j$ by bounded induction on time. Thus the output is a total bounded function. Paths are read most significant bit first. For a first bit $s$ followed by a path $\tau$ of length $j$,
$$
                  T_{j+1}(u,s\tau)=T_j(D(u,s),\tau).
$$
To check this, compare the two witnessing computations one step apart by bounded induction. One need not assume the shifted witness itself belongs to the decoder's family.

Every pair $u_0,u_1<B$ is realized as $D(u,0),D(u,1)$ for some $u$ by two updates. Consequently for any one bounded-definable $G:[B]\to[B]$ we have
$$
 \forall j\le b\quad
 \forall \pi\in\{0,1\}^{b-j}\quad
 \exists u<B\quad\forall\tau\in\{0,1\}^j\quad T_j(u,\tau)=G(\pi\tau).
$$
This is bounded induction on $j$. For $j=0$ take the value of $G$. For the next step pair the two roots for $\pi0,\pi1$. Apply this to $G(x)=(T_b(x,x)+1)\bmod B$. At $j=b$, evaluate at the representing root itself to obtain a contradiction. This is the binary-tree diagonal of [1] with its transcript supplied by the update assumption.

## 5. Recovering a long implicit message from a predictor

Fix a positive integer $d$, put $\epsilon=H^{-d}$ and let $b=O(H)$ as above. A message consists of $b(b+1)$ bits, specified by a fixed bounded formula $M(i,j)$ for $0\le i\le b$, $0\le j<b$. The argument below works for any such formula. The decoder will be independent of that formula. This independence is crucial in Section 6.

We give a local decoding argument related to implicit list decoding of Reed–Muller codes [8,9]. All expectations in this section are **exact short sums divided by their lengths**. Every summation domain has size at most a fixed power of $H$, including any fixed number of products of these domains. A finite union bound here is just a pointwise sum of indicators and a short double sum. We never sum over messages, predictors or lists of polynomials.

### 5.1. Encoding and restrictions to curves

Take $s=\lceil H^{1/10}\rceil$, $m=40$, $h=2m(s-1)$ and choose a prime
$$
                    H^{2d+20}<p\le H^{11(2d+20)} .
$$
This is available by Section 1 with $y=H^{2d+20}$. The change of scale is essential here. Both dimensions in the short-sum contradiction are polynomial in $H$.

The grid $[s]^m$ has more than $b(b+1)$ points for infinite $H$. Assign the bits of the message to the first $b(b+1)$ grid points in lexicographic order and zero to the rest, obtaining values $M_y$ at $y\in[s]^m$. Define $F$ on $\mathbb{F}_p^m$ by
$$
 F(x)=\sum_{y\in[s]^m} M_y
      \prod_{\nu=1}^m\prod_{\substack{0\le l<s\\l\ne y_\nu}}
       \frac{x_\nu-l}{y_\nu-l}\pmod p. \tag{6}
$$
The products are computed modulo $p$ by short iteration and the sum by short summation. The value at a grid point is exactly its message bit. The formula requires only individual queries to the message. There is no coded array of all coefficients of $F$.

For $y,A,B\in\mathbb{F}_p^m$ consider
$$
                         C(t)=y+tA+t^2B.
$$
The function $t\mapsto F(C(t))$ is represented by a coded univariate polynomial of degree at most $h$. In fact each summand of (6) after substitution is a product of at most $m(s-1)$ quadratics times a constant. Its coefficient vector uses $O((h+1)\log p)$ bits, at most $H^{1/4}$ for large $H$. One can multiply successively by the quadratics and add these vectors over the grid by short iteration. Each transition computes the new entries individually modulo $p$ and packs them into one vector by bounded induction. At each step evaluation agrees with the corresponding partial product or sum, by bounded induction with $t$ as an extra parameter. Two distinct such degree-bounded polynomials agree at at most $h$ field arguments, by induction on the degree and synthetic division at a root. Coefficients for the division fit the same size bound and roots are counted by short sums.

Let $l_p=\lceil\log_2 p\rceil$. For $v$ an $l_p$-bit word and $u\in\mathbb{F}_p$, set $\chi_v(u)=(-1)^{v\cdot\operatorname{bin}_{l_p}(u)}$, using the binary dot product. For $u\ne u'$, the short average of $\chi_v(u)\chi_v(u')$ over $v$ vanishes by flipping a differing bit.

### 5.2. One anchor recovers all entries

Suppose a fixed bounded predictor $g(x,v)\in\{-1,1\}$ satisfies
$$
             \mathbb{E}_{x,v}\,g(x,v)\chi_v(F(x))\ge\epsilon/2,
                        \qquad x\in\mathbb{F}_p^m. \tag{7}
$$
We will recover all the message bits from this predictor and **one** pair $z\in\mathbb{F}_p^m,\ u=F(z)$. Here is the bounded decoder for a bit at $y$.

For each $B\in\mathbb{F}_p^m$ use $A=z-y-B$, so $C(1)=z$. Search for a unique polynomial $Q$ of degree at most $h$ with
$$
 Q(1)=u,\quad
      \mathbb{E}_{t\ne0,v} g(C(t),v)\chi_v(Q(t))\ge\delta,
                    \qquad \delta=\epsilon/4. \tag{8}
$$
Search over canonical coefficient vectors by bounded quantification. If there is a unique such polynomial, return its value at zero when this is a bit. Use zero as default in every other case. Output the majority of these bits over $B$, taking zero in a tie. The search for $Q$ may be large. The outer majority uses a short sum over the polynomially many $B$.

To prove this works, fix $y$ and initially take $A,B$ independent and uniform. For distinct nonzero $t,t'$ the two points $C(t),C(t')$ are independent uniform field vectors. The determinant $tt'(t'-t)$ is nonzero and the change of variables has an explicit inverse. The mean over $t\ne0$ of
$$
                 \mathbb{E}_v\, g(C(t),v)\chi_v(F(C(t)))
$$
therefore has expectation at least $\epsilon/2$ and variance at most $1/(p-1)$. Expand the square and use the exact double sums. The probability that the true restriction $P(t)=F(C(t))$ fails the score test in (8) is at most $16/((p-1)\epsilon^2)$.

We must also eliminate competitors. For a fixed curve call $c\in\mathbb{F}_p^\times$ bad if some $Q\ne P$ of degree at most $h$ passes the score test and satisfies $Q(c)=P(c)$. Let $N$ be the number of bad $c$, a short sum. If $N>0$, select the least such $Q_c$ at each bad $c$. The same polynomial can occur at most $h$ times by the root bound. For $f_Q(t,v)=\chi_v(Q(t))$, distinct polynomials have inner product at most $h/(p-1)$ on $(t\ne0,v)$. By squaring the mean correlation and applying the finite Cauchy inequality,
$$
 \delta^2\le
 \mathbb{E}_{t\ne0,v}
      \left(\frac1N\sum_{c\ {\rm bad}} f_{Q_c}(t,v)\right)^2
 \le \frac hN+\frac h{p-1}.
$$
The equal pairs contribute at most $Nh$ before division by $N^2$. No enumeration of all high-scoring polynomials is needed. Thus $N\le 2h/\delta^2$ for infinite $H$.

For random $A,B$, the probability that the parameter **$c=1$** is bad equals the expected fraction of bad nonzero $c$. Indeed the change $(A,B)\mapsto(cA,c^2B)$ is a bijection for each nonzero $c$. It takes the curve to $C(ct)$, and $Q(t)\mapsto Q(ct)$ preserves the score and carries agreement at $c$ to agreement at one. Thus the probability of a competitor at one is at most $2h/((p-1)\delta^2)$.

Combining the bounds, the error probability at this $y$ for a uniform pair $(z,B)=(y+A+B,B)$ and correct anchor value is at most
$$
        \frac{16}{(p-1)\epsilon^2}+
        \frac{2h}{(p-1)\delta^2}<H^{-12}.
$$
The change of variables is again explicit. For at most a fraction $2H^{-12}$ of the $z$ can the majority at $y$ be wrong. Sum over the $b(b+1)$ requested bits. The total is less than one, so one $z$ works for all bits simultaneously. This proves the assertion. **The evaluation procedure uses $g,z,u$ only**, together with fixed ambient parameters and the requested index. In particular it uses neither the original formula for $M$ nor an oracle for $F$.

## 6. Proposed additive counting lemma at full length

For each fixed $C,d\ge1$ and bounded predicate $\mathcal A$ on $n\le CH$ bits I claim there is a uniform bounded formula for rationals $p_j(z)$ at $0\le j\le n$, $z$ of length $n-j$, satisfying
$$
 \begin{split}
 &0\le p_j(z)\le1,\qquad p_0(z)=\mathbf{1}_{\mathcal A}(z),\\
 &\left|p_j(z)-\frac{p_{j-1}(0z)+p_{j-1}(1z)}2\right|
                    \le \epsilon=H^{-d}\qquad (j>0).
 \end{split} \tag{9}
$$
All values have a common polynomially bounded denominator. There is one formula for the entries, with $j,z$ as inputs. There is no coded table of the tree. The lemma is immediate for $n=0$, so suppose $n\ge1$.

### 6.1. From a failed estimate to a short predictor

In either pass use the corresponding $e$ from Section 3, and set
$$
 b=2^{54}(C+1)H.
$$
In this section $b$ is a bit length, as in Sections 4–5. Use $p,l_p$ from Section 5. Take $l=l_p+(d+5)\lceil\log_2 H\rceil$, $w=ml+l_p$ with $m=40$ as in Section 5. Given any implicit message of that section define a bit on $w$ bits by
$$
             h_M(a,v)=v\cdot\operatorname{bin}_{l_p}
                        (F(a\bmod p))\pmod 2,
$$
where $a$ consists of $m$ blocks of $l$ bits each, residues taken block by block. The domain has polynomial size in $H$. 

We have $L\le w\le K L$ for some standard $K$ depending on $d$. Take the appropriate design from Section 3. Suppose that for each fixed seed predicate on $t$ bits we already have a uniform tree (1) with $\eta\le H^{-d-10}$. We may take the tree to be exactly constant on any predicate that is everywhere zero or everywhere one, by testing these alternatives with a bounded quantifier. In the first pass we have this hypothesis by exact short sums. In the second we will have it by the first pass with precision exponent $d+10$.

For a seed $r$ define bit $j$ of the output as $h_M(r|_{S_j})$. Let $G_{M,j}(r)$ be the first $j$ bits in order. Although this word may have full length $O(H)$, it is constructed by individually testing its bits and appending them by bounded induction. The tests themselves need no history of preceding output bits. Let $p_j^M(z)$ be the root of the available seed tree for the predicate
$$
                  U_{j,z}(r)=\mathcal A(G_{M,j}(r)\,z).
$$
Use one fixed formula with $j,z$ as parameters, including at $j=0$ where the predicate is constant. The denominator in the first pass can be taken to be $2^t$. In the second it is the denominator provided by the first pass on the seed length, common to all these predicates. Within each pass the relevant lengths depend only on $H,n,d$ and fixed constants.

Suppose (9) fails for $p^M$ at $j,z$. Apply (2) to $S_j$ and the three predicates $U_{j,z},U_{j-1,0z},U_{j-1,1z}$ in that order. Their combined root has absolute value greater than $\epsilon$, and $2t\eta<\epsilon/2$. Thus some fixing of the bits outside $S_j$ gives a discrepancy greater than $\epsilon/2$ in absolute value under exact uniform averaging on the current $w$ bits.

Under this fixing, each earlier output bit is a function of fewer than $e$ of the current $w$ bits. Record its truth table in at most $2^e$ bits. The positions of the overlaps are determined by the design and $j$. For any current input the tables supply the earlier prefix. Compute the two membership bits $A_0,A_1$ by applying $\mathcal A$ to that prefix, a proposed next bit and the suffix $z$. The discrepancy on the current bits is the mean of
$$
                   A_{h_M(a,v)}-(A_0+A_1)/2.
$$
If the mean is positive, predict the choice with larger membership bit when the bits differ. If negative choose the smaller one. On ties choose whichever constant bit gives at least half the ties correctly. The correlation of the sign of this prediction with $(-1)^{h_M(a,v)}$ exceeds $\epsilon$, since the nontie contribution is twice the absolute discrepancy. The predictor uses the tables, the suffix, the sign, the tie bit and $j$. The outside fixing itself is unnecessary.

To obtain precisely the field distribution of (7), partition each $l$-bit argument interval into full blocks of length $p$ and a final remainder. The fraction outside the product of full blocks is at most $mp/2^l\le m H^{-d-5}$. Hence some tuple of full block indices gives correlation at least $\epsilon/2$ on the field cube and all $v$. Store these indices and apply the predictor to the corresponding representatives of the field arguments. These comparisons use actual short sums. Thus a failure produces a predictor of the required form in (7).

### 6.2. The single decoder

Define the fixed decoder $D(c,i)$ as follows, **before choosing any message formula**. A $b$-bit description $c$ contains fixed slots for the preceding predictor data, including $n$ table slots of $2^e$ bits each, an $n$-bit padded suffix, the control indices and bits and full block indices. It also contains a field point and a field value for Section 5.2. By (3) or (4) this takes at most
$$
                      (2^e+1)n+O_{C,d}(\log H)<b
$$
bits. On malformed data use zero. For any well-formed data, the predicted sign is computed by the rule of Section 6.1 from the supplied tables and $\mathcal A$ regardless of whether any message could have produced the tables. Apply Section 5.2 with the supplied anchor to the $b$ bit locations in word $i$ and return that word. It exists by bounded induction appending its individually specified bits. The decoder is total with output in $[2^b]$.

We have proved the following implication for any fixed bounded formula for a message.
$$
 \text{if }p^M\text{ fails (9), then }
       \exists c'<2^b\ \forall i\le b\quad D(c',i)=M_i, \tag{10}
$$
where $M_i$ denotes word $i$. The proof constructs the tables by specifying their bits, using a fixed number of $O(H)$-bit fields. For example, the bit of the table for an earlier position is computed by inserting its overlap assignment into the fixed outside bits and evaluating $h_M$ once. A partial concatenation through any given bit is bounded by $2^b$. The anchor from Section 5.2 works simultaneously for the entire message. The predictor and decoder are the same formulas for every message with the same ambient data.

### 6.3. Order of definitions and the missed change

Now apply the update lemma of Section 4 to **this** $D$. Take the least triple $c,i,w'$ witnessing that the change is impossible, by bounded search with an arbitrary fixed lexicographic convention. Use the message formula
$$
                       M_j=
           \begin{cases}
              w'&j=i,\\
              D(c,j)&j\ne i.
           \end{cases} \tag{11}
$$
This defines entries of the long message, using only parameters of $O(H)$ bits besides the original data. In (6) each bit is queried as needed. By the choice of the triple, the conclusion of (10) is false. Thus $p_j(z)=p^M_j(z)$ satisfies (9) for every $j,z$.

To check the logical dependencies, the decoder uses a predictor which calls the given $\mathcal A$ on strings reconstructed from **supplied table bits**. It does not construct an output of the generator or ask whether the tables are genuine. The new message calls this decoder. The polynomial and generator for that message then use its bits. Finally the previously available seed estimator is applied to $\mathcal A$ on the generator outputs. The proof of (10) is instantiated with this one message formula, without a universal quantifier over formulas or satisfaction predicates. The impossible-change test itself is bounded, including the quantifier over alternate descriptions. There is no requirement that the truth table of $h_M$ fit into an element of the model.

**Completing the two passes.** First instantiate the proof for arbitrary fixed $d$ and $n\le H^{1/3}$, with design (3) and the exact seed trees. This proves (9) at that length for each fixed predicate. For a full length $n\le CH$, build the second decoder with design (4) and define (11) for this decoder. The resulting predicate $U_{j,z}$ of its $t\le H^{1/3}$ seed bits is now a fixed bounded formula. Use the first result for this formula at precision exponent $d+10$, then apply (2) and the rest of the proof for the second pass. In particular the second decoder never calls the first-pass estimator. The first-pass estimator may call the second decoder as part of evaluating its given seed predicate. This direction of dependence makes the construction finite.

For an indicator write $\nu(\mathcal A)=p_n(\emptyset)$ with the empty suffix as argument. Different predicates can have different missed changes. The common recurrence (9) allows the resulting estimates to be compared, as explained next.

## 7. Calculus for additive estimates

Put $L=\lceil\log_2 H\rceil$. Use (9) at any fixed multiple of $H$ bits, with any chosen inverse-polynomial precision and any fixed predicate with parameters. All cubes below have at most a fixed multiple of $H$ bits. The constant may be enlarged when applying the lemma to a new formula.

It is convenient to use functions taking values in a fixed bounded interval of rationals on a polynomial grid. The grid denominator may be $H^{O(1)}$, or any integer bounded by such a power. It is common to all values for a given test. After affine rescaling to $[0,1]$, average the estimate trees (9) for all the superlevel sets, taking their thresholds as parameters of one fixed formula. These are short sums with a common denominator and each tree may use its own missed change. This gives (9) for grid functions up to a constant rescaling of the error. We can round each resulting value to a fixed grid of mesh at most $H^{-D}$ after taking the estimates at higher precision. This gives a bounded formula denoted by $\mathbb{E}_x f(x)$. The precision exponent $D$ may be taken as large as needed. For a fixed finite collection of formulas the choices of messages need not agree. The notation denotes a construction on each formula separately.

Write $\zeta=H^{-D}$ and round to a dyadic mesh between $\zeta/2$ and $\zeta$, using indicators of positive levels up through the maximum. Use a sufficiently accurate instance of (9) so the grid tree has one-step errors at most $3\zeta$ including rounding, and leaf errors at most $\zeta$. In particular if two such trees $P,Q$ have leaf values differing by at most $e$ in one direction, then induction on $j$ gives, uniformly in the suffix,
$$
                        P_j(z)\le Q_j(z)+e+6j\zeta. \tag{12}
$$
This induction also applies to fixed linear combinations, multiplying the error allowance by the sum of absolute coefficients. With dimension at most $C H$, a constant number of applications of the following elementary rules has error at most $O(H^{10}\zeta)$ when only fixed bounded coefficients occur. In item 5 any further factor from the number of terms is accounted for separately.

1. Pointwise inequalities, constant functions, and linear combinations pass to estimates by induction in (9), at cost $O((1+n)\zeta)$ in $n$ bits. This includes comparisons between different formulas for the same function.
2. An estimate on concatenated blocks agrees with taking the first block's estimate for each fixed suffix and then the second block's estimate. At the interface compare the two trees for the first block by (9), then propagate this bound up the remaining levels. The inner estimates are bounded formulas with fixed grid, so an outer estimate is available. The error is again $O((1+n)\zeta)$. We only nest a fixed number of formulas.
3. Flipping a specified bit, or interchanging two adjacent bits, preserves estimates with error $O((1+n)\zeta)$. Compare the two subtrees through one or two branching levels, aligning equal leaves or already compared lower subtrees. Permuting blocks and translating by a fixed binary word thus costs $O((1+n)^3\zeta)$. These statements for long sequences of swaps follow by bounded induction on the swap number, using a uniform formula for the intermediate bit order. For moving two blocks past one another, move one bit at a time across the other block. The intermediate index map is given by the two loop indices. No nonstandard-depth substitution of formulas is needed.
4. These facts give interchange of averages and changes of a block of variables by a translation depending on the other blocks, by doing the inner estimate first. Free dummy bits may be added or removed. On a domain of polynomial size, ordinary short averaging agrees with the estimate by the same tree induction, since the exact partial averages are available.
5. The rules apply to polynomially many terms when partial sums have short definitions and bounded range, at a cost polynomial in their number. One can use the two-term rule and induction on the partial sum, or average over an auxiliary block. For example, the estimate of a union is bounded above by the sum of the estimates with additive error $O(j(1+n)\zeta)$ for $j$ uniformly defined events on $n$ bits. Apply the two-event inequality to the partial unions by induction. No product of a long sequence of rational denominators is required.

Throughout, approximate averages of bounded quantities can be restricted to the known range by clipping. Products of a fixed number of grid values still have polynomial denominators. In the iterative estimates below one reuses a fixed mesh by rounding, or defines each intermediate function by a single average on a concatenated seed. Thus larger precision does not increase the number of bits for indexing a cube by a power of $H$. The precision and the other standard constants are chosen before the formulas are fixed.

Here is an explicit verification of the interchange used in item 3. Let $P$ estimate $f$ and $Q$ estimate $f$ with positions $i,i+1$ interchanged, numbering from one. At level $i-1$, compare $P_{i-1}(uvz)$ with $Q_{i-1}(vuz)$ by (12) on the first $i-1$ bits, for each $u,v\in\{0,1\}$. Their true leaves coincide. At level $i+1$ each value is within $6\zeta$ of the mean of its four lower values. Reindexing those four terms aligns the pairs. The remaining levels add at most $6\zeta$ each to the difference by (1) with the rescaled tolerance. For a sequence of interchanges, the induction assertion compares the root for the original order with the root for the current order, allowing the step bound times the swap number. This compares estimates from independently chosen messages even when the changed order is a parameter.

## 8. Short descriptions of mixing translations

We need the following property for the group of $k$-bit words under exclusive-or, written $+$. Fix any target $P_0\ge1$. There is an explicit family of words $S(a)$ indexed by $d=O_{P_0,C}(L)$ bits, with $k\le C H$, such that for any two bounded-definable subsets $U,V$,
$$
 \left|\mathbb{E}_{a,x}\mathbf{1}_U(x)\mathbf{1}_V(x+S(a))
             -\mathbb{E}_x\mathbf{1}_U(x)\,\mathbb{E}_x\mathbf{1}_V(x)\right|
                    \le H^{-P_0}. \tag{13}
$$
The same family works on every shorter cube by taking prefixes of the words, since one can ignore the remaining bits. The precision parameter in Section 7 is sufficiently large relative to $P_0$. All uniform versions below allow extra parameters, including the other columns of a matrix.

The construction uses the derandomized squaring operation of Rozenman and Vadhan [6]. The estimates are given here because the ability to iterate such an operation on large sets under weak induction is essential.

### 8.1. Conventions for the energy estimates

For a list of shifts $S$ write $Tf(x)=\mathbb{E}_a f(x+S(a))$. Write
$$
 V(f)=\mathbb{E} f^2-(\mathbb{E} f)^2,\quad
 B_T(f,g)=\mathbb{E}_x[f(x)Tg(x)]-\mathbb{E} f\,\mathbb{E} g .
$$
Use functions of absolute value at most one. Below an equality using averages is understood up to the additive errors of Section 7. In particular $V(f)\ge -O(H^{10}\zeta)$ by expanding a square, $B_T$ is symmetric by translating $x$ for fixed $a$, and $\mathbb{E} Tf=\mathbb{E} f$. Constants cancel in either argument. For two independent applications of $T$, one has
$$
                  B_{T^2}(f,f)=V(Tf).
$$
Indeed expand using independent labels and translate the common point by the first shift. The square here is always an average over a pair of labels, so the equality uses only the rules above.

Use the inductive bound
$$
                  |B_T(f,f)|\le \lambda V(f)+E,\qquad 0\le\lambda\le1 . \tag{14}
$$
If it holds also for $(f\pm Tf)/2$, polarization gives
$$
              V(Tf)\le \frac{\lambda}{2-\lambda}V(f)
                             +4E+O(H^{10}\zeta). \tag{15}
$$
In detail, subtract the two quadratic forms to get $B_T(f,Tf)=V(Tf)$, and add the two variances to get $(V(f)+V(Tf))/2$. Move the term $\lambda V(Tf)/2$ to the left. The same polarization, with $g$ in place of $Tf$, bounds $|B_T(f,g)|$ by $\lambda(V(f)+V(g))/2+2E+O(H^{10}\zeta)$. The restrictions on which functions are needed for these steps are addressed in Section 8.5.

### 8.2. A small graph for coupling the labels

We need regular undirected graphs on $2^s$ vertices for $s\le C_1 L$, $L=\lceil\log_2 H\rceil$, with fixed degree $D_0=2^{128}$ and second eigenvalue in absolute value at most $1/4$ for the normalized adjacency operator. The precise assertion used is the squared-norm inequality for centered rational functions with bounded bit lengths as explained below. Loops and repeated edges are allowed. The neighbor function and inverse port are uniform bounded formulas. This is a version of the zig-zag construction [7]. The small size of the **label graph** is essential. The walks on the original cube may have exponentially more vertices.

Here are construction details to justify the arithmetic resources. Put $c_0=64$, $d_0=2^{c_0}$, $D_0=d_0^2$. A fixed $d_0$-regular graph with norm at most $1/100$ on the centered subspace is available for each $s\le8c_0$. For instance use a field of $2^{32}$ elements, and the translations whose bits are the binary dot products of $b$ with the coordinate vectors of $a^j$ for $0\le j<s$, with $a,b$ independent field elements. Every nontrivial parity has bias at most $s/2^{32}$ by polynomial root counting and cancellation over $b$. The binary characters diagonalize translations. Orthogonality follows by toggling a bit, so the claimed norm bound follows by the finite sum of squares formula. These graphs have fixed standard size. Repeat edges to give degree $D_0$ for the base cases.

For $s>8c_0$, split $s-8c_0=s_1+s_2$ as evenly as possible. Take the tensor product of the graphs for $s_1,s_2$ and square it. This gives a graph $G$ of degree $D_0^4=2^{8c_0}$ with contraction at most $1/16$ in norm on centered functions. To see the tensor bound, decompose a function into its mean in one coordinate and its deviation from that mean. The two parts remain orthogonal. The mean contracts in the other coordinate, and the deviation contracts in the first coordinate, while averaging is always nonexpanding. Squaring then multiplies the norm bounds.

A vertex of the new graph consists of a vertex of $G$ and an $8c_0$-bit port. Apply the fixed $d_0$-degree graph on the port, the edge rotation of $G$, and the port graph again. The rotation takes a directed edge to its reverse with the return port. Tensor products use the pair of return ports and squaring reverses the order of the two steps. The new rotation likewise reverses the whole three-step path, so the new degree is $D_0$. To verify the norm, write $P$ for averaging over the port, $U$ for the port walk and $J$ for the rotation permutation. The average $PJP$ acts on port means by the walk of $G$. On centered functions its norm is at most $1/16$. The difference
$$
                  UJU-PJP=(U-P)JU+PJ(U-P)
$$
has norm at most $2/100$. This uses the finite Cauchy inequality and gives more than enough slack for $1/4$. The norm statements denote inequalities of mean squares after clearing denominators. They need no eigenvalue calculation in the model.

**Uniformity of this construction.** For $s\le\lfloor L/8\rfloor$ all rotation tables through $s$ fit in $O(2^s(s+1)D_0)$ bits, well below $H$. Construct them by bounded induction. For the norm proof at these levels one can quantify over coded integer vectors after clearing a common denominator. For example allow entries of bit length at most $L^4-s L^2$ at level $s$ and center by subtracting the mean in the norm inequality. The full vector fits below $H$ bits for large $H$. Each appeal to a smaller graph uses a slice, mean, difference or a fixed number of graph averages of the given vector. Clearing the powers of two in these operations costs $O(s+1)$ bits per entry with a standard constant, less than $L^2$. The finite sums and squared inequalities are short. This proves the claimed contraction by bounded induction on $s$ with these explicit test bounds.

For $L/8<s\le C_1 L$ unfold the construction a **fixed** number of levels depending on $C_1$ until the subgraphs have at most $L/8$ bits. The norm proof at each of these top levels uses short sums, since $2^s\le H^{C_1}$, and the same algebra for specified bounded-definable test functions. Only the bottom slices have to be packed into vectors. For tests initially on grids of polynomial denominator, all values in these finitely many steps need $O_{C_1} (L)$ bits with the constant also depending on the grid. A fixed-level argument here avoids quantifying over tables with $H^{C_1}$ entries. The graphs for all needed $s$ have a uniform description by this finite unfolding.

Let $R_s(a,b)$ be the endpoint of $l$ steps on this graph from label $a$, using $128l$ fresh bits $b$, where $1\le l\le C_2 L$ for a fixed $C_2$. The kernel has contraction at most $4^{-l}$. Indeed the values after $j$ steps are computed by short averaging over all $2^{128j}$ paths. A single path uses short iteration on $O(L)$ bits. The contraction inequality applies to this uniform family, with $O_{C_2}(L)$ additional denominator bits. Induct on $j$ in the squared norm. These are exact short calculations on the label cube. In particular for any of the grid functions $g$ on the label space,
$$
 \left|\mathbb{E}_{a,b}g(a)g(R_s(a,b))-(\mathbb{E}_a g(a))^2\right|
                     \le 4^{-l} V(g)
$$
with ordinary short averages. The inequality also holds to within rounding errors with Section 7's averages.

### 8.3. Squaring the walk on the large cube

For an $m$-bit cube start by choosing one of $D_1=2^{\lceil\log_2 m\rceil}$ coordinates uniformly and an independent fair bit. Flip that coordinate when the bit is one, with a dummy coordinate giving no change. Take $m\ge1$. This walk satisfies (14) with $\lambda=1-1/(8m^2)$ and polynomially small additive error. For each coordinate the corresponding lazy quadratic form is nonnegative up to rounding, as is seen by averaging the square of the mean of the two neighboring values after centering. The loss from the variance, averaged over coordinates, is
$$
               \frac1{4D_1}\sum_{i=1}^{m}\mathbb{E}_x
                            (f(x)-f(x+e_i))^2 .
$$
On the other hand $2V(f)=\mathbb{E}_{x,y}(f(x)-f(y))^2$. Replace the bits of $x$ by those of $y$ successively. The squared difference is at most $m$ times the sum of the squared successive differences by the short Cauchy inequality. The point before each replacement has the uniform estimate by bit reordering and free variables. Its squared change is bounded by the squared change on a flip. This proves the initial bound with slack. All sums here have length $O(H)$.

For current shifts $S$ on $s$ label bits and the preceding label graph use the new shifts
$$
                          S(a)+S(R_s(a,b)). \tag{16}
$$
The new label length is only $s+128l$. Write $g=Tf$. For fixed $a,b$ translate the starting point by $S(a)$. At each fixed translated point $x$, the two factors are the same function of the two labels, namely $u\mapsto f(x+S(u))$. By Section 8.2, the new quadratic form differs from that of two independent steps by at most
$$
           4^{-l}\bigl(V(f)-V(g)\bigr)+O(H^{10}\zeta).
$$
Indeed the mean over $x$ of the variance over labels is $V(f)-V(g)$, by translating each second moment. In particular the error includes the **variance lost** by the old walk. This factor allows constant $l$ at the beginning, when the gap is tiny. No individual entries of the large transition matrix are estimated.

### 8.4. Keeping the label length logarithmic

For $m\le C H$ use the following schedule. First set $\gamma=1/(8m^2)$ and $\lambda=1-\gamma$. While $\gamma\le 1/2$ use $l=3$ and replace $\gamma$ by $5\gamma/4$. This is allowed by (15) and (16), since
$$
      (1-4^{-3})\left(1-\frac{\lambda}{2-\lambda}\right)
              =(1-4^{-3})\frac{2\gamma}{1+\gamma}
                   \ge \frac54\gamma .
$$
Indeed the bound on the new absolute quadratic form is $(1-4^{-l})V(g)+4^{-l}V(f)$ plus rounding error. Next use two more steps with $l=3$. Starting with coefficient at most $1/2$, the recurrence $u\mapsto(1-4^{-3})u/(2-u)+4^{-3}$ gives a value less than $1/4$ after two steps. One may use $1/4$ thereafter.

For the high-accuracy phase we use a sharper polarization. Apply (14) to $(\lambda f+g)/2$ and $(\lambda f-g)/2$ with $g=Tf$. The difference of their quadratic forms is $\lambda V(g)$ up to rounding, and the sum of their variances is $(\lambda^2 V(f)+V(g))/2$. Consequently
$$
             V(g)\le\lambda^2 V(f)+(4E+O(H^{10}\zeta))/\lambda .
$$
At coefficient $\lambda=2^{-v}$, starting with $v=2$, use $l=v$ so $4^{-l}=\lambda^2$. The next coefficient may therefore be $2\lambda^2$, which replaces $v$ by $2v-1$. Stop as soon as $v\ge(P_0+2)L$. The values of $v-1$ double. The sum of $v$ over all these steps is $O_{P_0}(L)$, and the product of the error multipliers $4/\lambda$ is only $2^{O_{P_0}(L)}$. The first phase has $O_C(L)$ steps with constant error multiplier. All the accumulated errors are therefore bounded by a fixed power of $H$ times $\zeta$. Use sufficiently large fixed $D$. Final polarization gives (13) with the requested precision. The total label length is $O_{P_0,C}(L)$, as required for the fixed constants $C_1,C_2$ in Section 8.2. The schedules are computed by short iteration with rational numerators and denominators of polynomial size in $H$.

### 8.5. Uniform formulas and the induction on walks

The induction cannot quantify over arbitrary functions on the large cube. For one bounded formula $h(j,c,x)$ specified below, the assertion at $j$ has the form
$$
 \forall c<2^{b'}\quad
 \bigl(\mathrm{Valid}(j,c)\ \Rightarrow\
 |B_{T_j}(h_{j,c},h_{j,c})|\le\lambda_j V(h_{j,c})+E_j\bigr),
$$
where $b'=O_{C,P_0}(L^2)$ and $h_{j,c}(x)=h(j,c,x)$. The free parameters of the original test are held fixed. The stage coefficients and error bounds are uniform functions of $j$. I describe the two ingredients of this formula in their order of definition.

First every list of shifts is evaluated by one bounded formula at its label and stage. In a tree of $j$ applications of (16), a path word of $j$ bits tells which child label to take at each split. The left label is the prefix $a$, and the right label is $R_s(a,b)$. Each child label has at most $O_{C,P_0}(L)$ bits. There are $2^j\le H^{O(1)}$ leaves. Compute each output bit by the parity of the initial shifts at the leaves, using short sums. The label updates on a path use short iteration. All stage lengths may be recomputed or recorded in $O_{C,P_0}(L^2)$ bits. This describes the lists without storing an array of $H$-bit words at the leaves. Splitting the leaves on the first path bit verifies (16) by the addition rule for short sums.

Second, fix a bounded grid test formula $f$ with parameters. For $J$ squarings, number the walks $T_0,\ldots,T_J$. At level $j$ prove (14) for the following uniform family. A description selects any subsequence of stages $J-1,J-2,\ldots,j$ in that order. At each selected stage $i$ record a sign. Average over **one** seed consisting of separate selector bits and independent labels for these stages. Start with the argument $x$ and scalar $1$. For each selected stage do the following.

* If the selector is one, add that stage's shift to the argument and multiply the scalar by the recorded sign.
* Otherwise leave the argument unchanged and multiply the scalar by $\alpha_i$, where $\alpha_i=1$ in the first phase including its two extra steps and $\alpha_i=2^{-v_i}$ in the high-accuracy phase.

The value averaged is the resulting scalar times $f$ at the resulting argument. The scalar is a sign times a power of two with denominator at most $2^{\sum_i v_i}=H^{O(1)}$, using zero for the first-phase exponents. The translated argument is obtained bit by bit by summing parities. The whole extra seed and the description have $O_{C,P_0}(L^2)$ bits. Use a single rounded estimate for the whole seed. Thus the test is given by one fixed bounded formula, including the empty description which represents $f$ itself up to rounding.

For any description at level $j+1$ giving $h$, append stage $j$ to it. The resulting two descriptions at level $j$ represent $(\alpha_j h\pm T_jh)/2$ up to $O(H^{10}\zeta)$ pointwise. Split off the selector and the label, and use the block rules of Section 7. The inner expression uses the same translated argument because addition of the shifts commutes. The unused label is free. Replacing a test by a uniformly close one changes its variance and quadratic form by at most a constant times the uniform error plus the elementary averaging errors, by boundedness. These are precisely the two tests needed in each induction step. The initial bound holds for every description by the initial calculation. This proves an induction statement about **codes** of descriptions with all parameters bounded. For the final bilinear estimate start with each of the two fixed polarized tests $(f\pm g)/2$.

The label-graph calculation is invoked on the fixed formula for $u\mapsto h(x+S(u))$, treating the stage, description and $x$ as parameters. Computing the shift lists requires only the graph rotations. It does not involve the estimates of the tests. This gives a finite ordering of the formula constructions. In particular no truth predicate for formulas of variable depth is required.

For precision one may take $H^{20}\zeta$ as a bound for one step's elementary errors before amplification for all sufficiently large $H$. Here sums over the short label cube in the norm inequality are exact, and its normalizations are transferred by the block rule, without a separate error for each path. The other sums in the initial bound use $O_C(H)$ terms. The inductive error can be taken to satisfy $E_0=H^{20}\zeta$, $E_{j+1}=8\cdot 2^{v_j}(E_j+H^{20}\zeta)$, again setting $v_j=0$ in the first phase. These are short dyadic calculations after removing the common factor. Since $J+\sum v_j\le K L$ for a fixed $K$ depending only on $P_0,C$, taking $D>10K+P_0+50$ suffices. The construction of the shifts is independent of $D$.

## 9. Turning additive estimates into relative estimates at full length

We need relative estimates for disjoint unions, with no arbitrary rearrangement rule. The input labels will be all $n$-bit words, $1\le n\le C H$ for fixed $C$. All sets are bounded-definable with parameters. Fix a positive integer $a$ measuring the desired accuracy, set $b_0=a+10$, $\tau=H^{-b_0}$, $P_0=10b_0+50$, and take the precision in Section 7 sufficiently high for Section 8 and for the polynomial number of additional comparisons below. Write $\xi=H^{-P_0}$ for the absolute error allowance in the elementary mixing and averaging steps. Constants in $O$ estimates are standard.

Take $u$ the largest power of two at most $L/8$ and let $q=2^u$. Work over a field $\mathbb{F}_q$ with an additive binary basis. Divide inputs into $r_0=\lceil n/u\rceil$ consecutive $u$-bit blocks, padding the last block with fixed zeros. Round $3n+(b_0+10)L$ up to a multiple $k_*$ of $u$. Read a $k_*$-bit word as a vector over the field.

For completeness the small field exists with its tables in the available space. Start with $\mathbb{F}_2$. In each field the values of $t^2+t$ occur in pairs $t,t+1$ and do not exhaust the field. This follows by ordinary short counting, for instance by summing the exact preimage multiplicities. Choose a missing value $c$ and adjoin a root of $T^2+T+c$. Pairs of old elements represent this extension and addition is coordinatewise. The product of a nonzero element with its conjugate under $T\mapsto T+1$ is a nonzero old element, giving the inverse directly. Induct on the doublings up to dimension $u$. All operation tables together use $O(q^2(L+1)^2)$ bits, below $H$ since $q\le H^{1/8}$. This argument uses no assertion about extensions of a field of $2^n$ elements.

Use (13) on $k_*$ bits with the fixed constant there enlarged for this length. Give the input blocks independent labels $\rho=(\rho_1,\ldots,\rho_{r_0})$ from this one shift list. Define
$$
          h_{\rho,k}(x)=\left.\left(\sum_{i=1}^{r_0} x_i S(\rho_i)\right)\right|_k,
             \qquad I_k(A,\rho)=\{h_{\rho,k}(x):x\in A\}.
$$
Each $x_i$ is one field element. Multiply on all output blocks **before** restricting to the first $k$ bits. Addition is exclusive-or. The tuple has $O_{C,P_0}((1+n/u)L)=O_{C,P_0}(H)$ bits, since $u>L/16$. This is where grouping the input bits is necessary for the linear budget. Hash evaluation uses short sums per output bit. The tuple may be treated as a single parameter or averaged over as a block.

For every nonzero field element $\beta$, (13) still holds up to $O(\xi)$ for shifts $(\beta S(a))|_k$. Indeed lift both tests to the full cube by ignoring spare bits, then apply (13) to the tests composed with multiplication by $\beta$. To change the uniform variable back, multiplication by $\beta$ on a **single** block is a permutation of a polynomial-size set. Its effect on the estimate is bounded by the short-average and block rules of Section 7, also with every other block fixed. Apply this to successive blocks using one formula for multiplication on the first $j$ blocks, with $j$ a parameter. This costs $O(H^{11}\zeta)$ overall. Choosing $D$ larger if necessary absorbs this in $\xi$. This use of invertibility is confined to the individual small blocks.

Let $d_k(A,\rho)$ be the estimated density of $I_k(A,\rho)$ on $k$ bits, $M_k(A)$ its maximum over $\rho$, and $p_k(A)$ its average over $\rho$. Use the exact value on the zero-bit cube and use exact zero and one for the empty and full indicator. These choices satisfy the same error estimates. All maxima exist by bounded search. Membership in an image uses one bounded existential quantifier. We work with the same formulas for all levels, with the level as a parameter.

### 9.1. Maximum density versus mean density

For a fixed level abbreviate $M=M_k(A)$ and $p=p_k(A)$. Set $W=H^3$, so $r_0 q^2\le W$. Then
$$
                     M-O(W\xi)-W M^2\le p\le M+O(\xi). \tag{17}
$$

Fix all labels except coordinate $i$. For each $c\in\mathbb{F}_q$ let $V_c$ be the image of the inputs in $A$ having $x_i=c$, with the contribution of block $i$ omitted. The image is the union of
$$
                           V_c+(cS(\rho_i))|_k.
$$
Each $V_c$ has estimated density at most $M+O(\xi)$ by containment after translation. The density of the union for any old choice of $\rho_i$ is at most the sum of those densities plus $O(q\xi)$. For different $c,d$ the expected intersection density over a fresh choice of $\rho_i$ is at most $M^2+O(\xi)$. Translate by the first shift and use the mixing inequality just proved with $\beta=c+d\ne0$. All tests used here have a fixed formula with $i,c,d$ and the remaining labels as parameters.

By the two-term inclusion-exclusion inequality, the mean union density over the fresh choice is at least the sum of the densities minus $q^2(M^2+O(\xi))$. This inequality follows pointwise by counting the number of hits in the short list. For transfer to estimates one can normalize each sum by a power of two at least $q^2$ and use a dummy index block with the short-average rule. Thus the loss after removing the normalization is at most $O(q^2\xi)$. Start at a maximizing tuple and replace the labels one by one by independent variable labels.

Let $a_i$ be the average of $d_k$ after the first $i$ replacements, with the remaining labels taken from the maximizing tuple. The one-coordinate comparison holds for every fixing of the other labels. Average it over just the previously replaced labels and combine the blocks. It gives $a_i\ge a_{i-1}-q^2 M^2-O(q^2\xi)$. These averages have a common bounded definition, using $i$ to separate the variable prefix from the fixed suffix. Thus bounded induction gives (17) from $a_0=M$ and $a_{r_0}=p$, up to the elementary errors.

The same argument bounds the chance of a bucket with more than one preimage. Any two different preimages differ in some block $i$. The bucket then lies in one of the preceding intersections for that coordinate. By the union bound over the $r_0$ coordinates and the pairs of block values its estimated density, averaged over $\rho$, is at most
$$
                             W M^2+O(W\xi). \tag{18}
$$
This avoids a union bound over exponentially many pairs of input words. In particular for disjoint $A_1,A_2$ with union $A$,
$$
 p_k(A)\le p_k(A_1)+p_k(A_2)+O(\xi),\qquad
 p_k(A_1)+p_k(A_2)\le p_k(A)+W M_k(A)^2+O(W\xi). \tag{19}
$$

There is a second use of (18). The two one-bit extensions of a bucket at level $k$ contribute zero, one or two hits at $k+1$. The last case implies two distinct preimages at $k$. The prefix convention for a single list of shifts is important here. By first averaging the final bit we have
$$
       -O(\xi)\le 2p_{k+1}(A)-p_k(A)
                           \le W M_k(A)^2+O(W\xi). \tag{20}
$$
For each fixed tuple the shorter image is the projection of the longer one, hence
$$
              M_{k+1}\le M_k+O(\xi),\qquad M_k\le 2M_{k+1}+O(\xi). \tag{21}
$$

### 9.2. Comparisons conditional on success

For nonempty $A$ call a level successful if $M_k(A)\le\tau$. A set with such a level is called successful. For now suppose the set is successful, and let $k_A$ be its first successful level. We have $M_0=1$, so $k_A>0$. By (21), $M_{k_A}\ge \tau/2-O(\xi)$, and $M_j\le\tau+O(k_*\xi)$ at every later level.

By (17) and (21),
$$
       \tau/3\le p_{k_A}(A)\le 2\tau,\qquad
       M_j(A)\le2\tau \quad(k_A\le j\le k_*). \tag{22}
$$
Define $R(A)=2^{k_A}p_{k_A}(A)$ and $R(\varnothing)=0$.

We give details about scaling across levels. For $j\ge k_A$, (17) implies $M_j\le 2p_j+O(W\xi)$ since $W M_j\le2W\tau$. Thus (20) implies for a fixed $C_0$,
$$
       p_j-C_0 W^2\xi\le 2p_{j+1}
                   \le(1+C_0 W\tau)p_j+C_0 W^2\xi .
$$
It follows for every $j$ in this range that
$$
 \left|p_j(A)-2^{-j}R(A)\right|
    \le O(k_* W\tau)\,2^{-j}R(A)+O(W^2\xi). \tag{23}
$$
For example use the upper bound $(1+2C_0(j-k_A)W\tau)2^{-j}R(A)+4C_0 W^2\xi$ and the lower bound $2^{-j}R(A)-4C_0 W^2\xi$. They are inductive because $2C_0 k_* W\tau<1/2$ and the additive error is contracted by the factor near $1/2$. These are bounded formulas after clearing denominators. The only large new denominators are powers of two with $O(H)$ bits. In particular the error in (23) is measured in density units at the **new** level. It is not multiplied by $2^{j-k_A}$.

**Disjoint additivity on successful sets.** Assume all nonempty sets in the following comparison are successful.

For a disjoint union $A=A_1\cup A_2$ compare the three estimates at the largest $j$ of their first successful levels, ignoring empty sets. At this level every density is in the sparse range and at least one of their defining densities is at least $\tau/3$. Equations (19), (22) and (23) give
$$
       |R(A)-R(A_1)-R(A_2)|
          \le O(H^4\tau)\bigl(R(A)+R(A_1)+R(A_2)\bigr). \tag{24}
$$
Indeed, after division by $2^j$ the additional collision term is $O(W\tau^2+W\xi)$ and the sum of the three scaled estimates is at least $\tau/3$. This proves (24) also for empty summands, using the zero convention. The same reasoning applies to different presentations of identical sets. At every level their densities agree up to the elementary errors, and (23) is used only at or after their own first successful levels.

### 9.3. Why every set has a successful level

It would be circular to assert that the terminal image has small density just because its domain has $2^n$ possible inputs. We prove success by induction **on a partition of the input**, using (23) and (24) only for sets already known to be successful. Call the empty set successful with estimate zero.

For a singleton the image is a singleton at every level for every tuple. A point on a $k$-bit cube has estimated density $2^{-k}+O((1+k)\zeta)$ by (9), comparing with the exact formula for the density of each of its sections. The same holds for $p_k$ with a further elementary error. Thus the singleton succeeds by $k=(b_0+2)L$, and $R$ at its first successful level lies between $1/2$ and $2$ since $2^{(b_0+2)L}O(\xi)$ is infinitesimal. The estimates of any two singletons agree to relative error $O(H^4\tau)$, either by this calculation or by comparison at the later level. This argument also applies to a formula defining a singleton by a parameter, by comparison at each level with the point indicator.

Fix any one predicate for $A$. For each prefix $\pi$ let $A_\pi$ consist of its members beginning with $\pi$, still viewed in the original $n$-bit cube and using **the same parameters and hash family**. Prove by bounded induction on $t\le n$ that for all prefixes of length $n-t$ the set $A_\pi$ is successful and
$$
                          R(A_\pi)\le 2\cdot 4^t. \tag{25}
$$
The bound uses just binary shifts. The base case was just proved. For the step each of the two children $E$ satisfies $R(E)\le 2\cdot 4^t$ and is successful. Hence by (22), (17) and (23),
$$
 \begin{split}
 M_{k_*}(E)&\le 2p_{k_*}(E)+O(W\xi)\\
            &\le 4\cdot 2^{-k_*}R(E)+O(W^2\xi)
             <\tau/4 .
 \end{split}
$$
Indeed $k_*\ge3n+(b_0+10)L$. For an empty child the inequality holds directly. By the pointwise union bound for each fixed tuple, the parent's $M_{k_*}$ is at most the sum of those of the children plus $O(\xi)$, hence at most $\tau$. The parent is now known to be successful. Apply (24) to it and its two children. Its estimate is at most $3/2$ times the sum of the two estimates, easily giving the induction bound at $t+1$. The argument uses a single uniform formula for the prefix sets, and can define $R$ provisionally as zero on failure to make the induction formula total.

This establishes success for the empty prefix and hence for the original predicate, by the identical-set comparison or by using the empty-prefix presentation from the outset. In detail the final step gives $M_{k_*}<3\tau/4$ also at the root, so a change of presentation costing $O(\xi)$ preserves success. The base case has the same slack at $k_*$. Consequently (24) is available without a success hypothesis for each fixed family of predicates.

## 10. Two decompositions of the domain

Let a fixed bounded formula define an injection $f:[m]\to[b]$ as in (A). For $m=0$ the assertion holds, and $b=0<m$ is impossible. Otherwise use an $n$-bit cube large enough to contain $[m]$, with $n\ge1$ and $n=O_C(H)$. For intervals $[l,r)$ within $[0,m)$ or $[0,b)$ respectively consider
$$
       U_{l,r}=\{i<m:l\le i<r\},\qquad
       V_{l,r}=\{i<m:l\le f(i)<r\}.
$$
Each family partitions at the midpoint of the interval. Each unit interval of the first gives a singleton, and each of the second gives a singleton or the empty set by injectivity. The two full sets have exactly the same members. There is no comparison under an arbitrary permutation of the cube.

Write $R_0>0$ for the estimate of a fixed singleton. By (24) and the singleton estimate there is a standard constant $K$ such that with $\rho=K H^4\tau$ the following two assertions hold. Each nonempty unit set has estimate in $(1\pm\rho)R_0$. Each parent estimate is within the factors $1\pm\rho$ of the sum of its children's estimates. Enlarge $K$ to cover the identical-set comparison as well. The symmetric form in (24) gives these two-sided factors by moving a term to the other side.

By bounded induction on $j$ for intervals of length $s'\le 2^j$,
$$
 (1-3(j+1)\rho)s'R_0\le R(U_{l,r})\le (1+3(j+1)\rho)s'R_0 .
$$
For $V$ the upper bound holds. Use $j$ only up to the bit length of the endpoints, so $3(j+1)\rho<1/2$. For the step apply the previous bounds at the two halves, then the parent comparison. The linear error allowance absorbs the product term since $3(j+1)\rho<1/2$. This induction concerns the estimates directly defined with the two endpoints as parameters. It stores no array of estimates.

Apply the bounds at the two full intervals, and use the identical-set comparison on $U_{0,m}=V_{0,b}$. After cancellation of $R_0$ we obtain $m\le(1+O_C(H^5\tau))b$, implying (A). For the factor-two statement, any remaining standard finite sizes are handled by finite case analysis on the graph of the formula. Finally the injection in Section 1.2 contradicts (A) at any infinite $X$ with the indicated prime gap. Every standard $X$ has a standard prime above it, so there is no greatest prime in any model of the theory if the foregoing proof is sound.

### Proof dependencies and limitations

All results above are intended for fixed bounded formulas. Constants may depend on the formulas, but no induction ranges over their syntax. In a nonstandard model the estimates written using $O$ stand for inequalities with standard constants. Inside an induction the error bound must be fixed in advance. The explicit linear bounds in Sections 7, 9 and 10 and the schedule in Section 8 are meant to implement this. Compactness yields an ordinary threshold for each fixed instance if there are no infinite counterexamples. The partial exponentiation used here is the usual bounded graph [10]. For example, the last exponent $i$ with $2^i\le X$ is obtained by bounded maximization, since $i\le X$ and the witness for the power is bounded by $X$. The next power exists by doubling. This gives $2^H\le X<2^{H+1}$. All powers of two up to exponent $K H$ for standard $K$ can then be obtained by taking factors of $2^{K H}\le X^K$, using the recurrence for the graph. The proof does not infer a value for an arbitrary exponent from the existence of the graph.

The proposed proof does not give the exact pigeonhole principle for a one-point excess at large $b$. The accuracy exponent $a$ in (A) is fixed. It also does not give a procedure for finding the prime in time polynomial in its bit length. In particular the bounded searches for a missing update and for curve polynomials can be very expensive. I make no priority claim for the component lemmas. Independent checking of the arithmetic formalization is needed.

## Appendix. Bounds to check when formalizing

Here $H=\lfloor\log_2 X\rfloor$ is infinite and $L=\lceil\log_2 H\rceil$. Each appearance of a fixed power in a formula means a standard exponent. The following checks are intended to make the accounting reproducible.

**Representing strings.** A variable field of length $u\le K H$ for standard $K$ uses endpoints bounded by $X^{K+1}$. A string with individually definable bits and a bound of this form exists by induction on the prefix length. At step $i$ one appends the specified bit to the previously obtained code by doubling and adding. The prefix formula includes agreement at all earlier indices. The same applies to a rectangular table when the product of its dimensions and its entry width fits that bound. The principle does not give a code for an array merely because each entry fits separately.

**Three different sizes of computation.** The first design has $wQ=O_d(L)$ seed bits and $n\le H^{1/3}$ outputs. Its seed averages have length $2^{wQ}$, polynomial in $H$ with a large fixed exponent. Its prediction tables fit by (3). The second design has $wq\le H^{1/3}$ seed bits and up to $CH$ outputs. We never take an exact sum over its entire seed. The mask average (2) has only $2^w$ terms, and the prediction tables fit by (4). The degree-$h$ coefficients in Section 5 need $O_d(H^{1/10} L)$ bits per entire univariate polynomial and the number of grid points is $O(H^4)$. A transition can call a long bounded search, including one over all coefficient vectors. Its iterated **state** still has the stated small width. In contrast, the decoder has $b+1$ entries of $b$ bits each, and a code for the whole row would require order $H^2$ bits. Even the proof by contradiction in Section 4 only quantifies over the description $c$ of a row and queries the fixed formula $D$ at indices.

**Average on a small block.** For a bounded grid test $F(x,a)$ and $a$ of $s=O(L)$ bits, a section average over $a$ is an exact short sum divided by $2^s$. At each internal level of that short block the exact sum over the free bits is likewise available. The comparison (12) between this tree and the approximate one costs at most $(1+6s)\zeta$ for a fixed $x$, independent of the number of leaves. Reordering once and averaging over $x$ therefore costs $O(H^3\zeta)$ overall. This is the reason a label space with a very high polynomial exponent does not require precision proportional to its cardinality. The exact label-graph norm inequalities can be used before this comparison.

**Size of the final hash description.** The dimension $k_*$ in Section 9 is at most $(3C+b_0+12)H$ at large $H$. Choose the schedule of Section 8 for this enlarged constant, then the constants in the graph construction, then $D$ for the precision. Let $K'$ be a fixed bound on the number of label bits divided by $L$. Since $u>L/16$, the entire tuple uses at most $K'(16n+L)$ bits. A fixed number of such tuples, bucket words and inputs therefore remains within some fixed multiple of $H$. In applying Section 6 to predicates on these enlarged cubes, the constant in $b$ and the degree of the short-sum bounds may increase. None of these enlargements changes the graph schedule or the tuple length.

**Two inductive estimates.** In Section 8.5 the fixed formula for a test calls the shift evaluator at an index. The evaluator is defined by a sum over leaves using the rotation tables. It makes no calls to the test formula. In Section 9.3 the induction hypothesis for a child gives both the existence of its first successful level and a bound for the estimate there. Equation (23) is then used forward to the terminal level, where the factor $2^{-k_*}$ makes the inherited bound small. Only after the two terminal bounds on the children give success for the parent is (24) applied to the three sets. These two inductions would not be justified by an external assertion for standard depths alone.

## References

[1] J. B. Paris, A. J. Wilkie and A. R. Woods. [Provability of the pigeonhole principle and the existence of infinitely many primes](https://www.cs.umd.edu/users/gasarch/TOPICS/provephp.pdf). *Journal of Symbolic Logic* 53 (1988), 1235–1244. See Theorems 9, 10 and 11, and the proof of Theorem 1 for the binary-tree argument.

[2] A. Atserias. [Improved bounds on the Weak Pigeonhole Principle and infinitely many primes from weaker axioms](https://doi.org/10.1016/S0304-3975(02)00394-8). *Theoretical Computer Science* 295 (2003), 27–39.

[3] N. Nisan and A. Wigderson. [Hardness vs randomness](https://doi.org/10.1016/S0022-0000(05)80043-1). *Journal of Computer and System Sciences* 49 (1994), 149–167.

[4] E. Jeřábek. [Approximate counting in bounded arithmetic](https://doi.org/10.2178/jsl/1191333850). *Journal of Symbolic Logic* 72 (2007), 959–993.

[5] E. Jeřábek. [Approximate counting by hashing in bounded arithmetic](https://doi.org/10.2178/jsl/1245158087). *Journal of Symbolic Logic* 74 (2009), 829–860.

[6] E. Rozenman and S. Vadhan. [Derandomized squaring of graphs](https://salil.seas.harvard.edu/publications/derandomized-squaring-graphs). RANDOM 2005.

[7] O. Reingold, S. Vadhan and A. Wigderson. [Entropy waves, the zig-zag graph product, and new constant-degree expanders](https://annals.math.princeton.edu/2002/155-1/p04). *Annals of Mathematics* 155 (2002), 157–187.

[8] E. Jeřábek. [Weak pigeonhole principle, and randomized computation](https://users.math.cas.cz/~jerabek/papers/phd.pdf). Doctoral thesis, Charles University, 2005.

[9] M. Sudan, L. Trevisan and S. Vadhan. [Pseudorandom generators without the XOR lemma](https://people.csail.mit.edu/madhu/papers/1999/stv-journ.pdf). *Journal of Computer and System Sciences* 62 (2001), 236–266.

[10] S. R. Buss. [First-order proof theory of arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf). *Handbook of Proof Theory* (1998), Chapter II, especially p. 98 on the bounded graph of exponentiation.
