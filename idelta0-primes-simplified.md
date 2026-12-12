# Unbounded primes by bounded induction

Proposed proof, revised 12 December 2026

**Status.** This is an unverified research argument for an open problem. The central claim concerns arbitrary bounded-definable injections. Its application to primes uses a known reduction. A mistake in either the counting lemma or the passage from density to injectivity could invalidate the conclusion.

## Claim and proof map

Write $[m]=\{0,\ldots,m-1\}$. A bounded formula is a formula of the language of $I\Delta_0$ with bounded quantifiers and may have parameters of arbitrary size. Results about such formulas are schemas, one statement for each fixed choice of formulas.

**Proposed theorem.** For each fixed bounded formula, $I\Delta_0$ proves that it defines no injection $[2X]\to[X]$ for $X>0$. In fact, for any fixed positive integers $a,C$ and all sufficiently large $X$, put $H=\lfloor\log_2 X\rfloor$. For $m,b\le X^C$, if the formula defines an injection $[m]\to[b]$, then
$$
                         m\le (1+H^{-a})b. \tag{A}
$$

**Application.** By the argument of Paris, Wilkie and Woods [1, Theorem 11], a prime gap on $(X,X^{11}]$ for infinite $X$ would produce a bounded-definable injection of $9XH$ objects into $8XH$ slots. Section 1.2 recalls the construction. Thus the proposed theorem would give
$$
            I\Delta_0\vdash \forall X\,\exists p>X\ \operatorname{Prime}(p).
$$

**What changed.** The proof now uses one induction on intervals in the target. For an interval of length at most $q^j$, project its inverse image into a cube of size $Dq^j$, where $D$ and $q$ are fixed powers of two of polynomial size in $H$. Bound the density in **every** permitted projection by the interval length divided by $Dq^j$, plus a small error. Going from a child to its parent costs a factor of $q$ in the number of children and gains the same factor in the density estimate. At the root the projection is the identity. Sections 7–9 give this argument, including a direct proof of mixing by four shears and four flips.

**How to audit the proof.** One can first assume the averaging-tree lemma (9) in §6 and read §§7–9. The key checks are the sign cancellations in (12) and the bounded definition of successive projections in (15). Then check §§2–6 for (9). The most sensitive dependency is that the decoder in §6.2 must be fixed before the choice of message. The two passes of the generator are separate formula constructions. No assertion quantifies over bounded formulas.

The short computations and the diagonal argument draw on Paris, Wilkie and Woods [1]. The approach to counting is motivated by [2–5,7,8].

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
Here are details avoiding a long product in the definition. Check that the blocks form a nondecreasing list of primes at most $y$ with no leading zeros. Check also, for every prime $p\le y$, that the number of occurrences is the largest $k$ with $p^k\mid y$. These are bounded tests. Occurrences are counted by the short sum over positions, using $a$ as size parameter for all $1\le y\le a^{11}$. For the valuation, powers are bounded by $y$ and one can use the bounded graph of exponentiation as in [1,9]. The empty string represents one.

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

### 1.3. Binary fields for short computations

For $k$ a power of two with $k=O(\log H)$ we can use a field of $2^k$ elements presented as $k$-bit words. Addition is XOR. Starting at $\mathbb F_2$, choose the least $c$ outside the image of $t\mapsto t^2+t$ and adjoin a root of $T^2+T+c$. The pairs $t,t+1$ have the same image, so short counting gives a missing value. Multiplication in the new field uses pairs of old entries. The conjugation $T\mapsto T+1$ gives a nonzero norm for every nonzero element, hence an inverse.

Store only the successive constants $c$ at the doublings. To define a product, evaluate the recursive multiplication on pairs by a depth-first traversal. A node calls a constant number of products at half the width. The stack contains $O(\log k)$ frames of $O(k)$ bits, and the total work is polynomial in $k$. For example $(a+bT)(a'+b' T)$ has coordinates $aa'+cbb'$ and $ab'+ba'+bb'$, using at most six subproducts. Section 1.1 gives this evaluation. Equivalently a whole computation tree here fits in $k^{O(1)}$ bits. Induction on the doublings proves the field laws for the chosen presentation and constructs the list of constants. Only fields of polynomial cardinality in $H$ occur. Full operation tables need never be packed. Finite sums and products in these fields use short iteration.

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
                    e=16,\qquad t\le H^{1/3},\qquad n2^e\le 2^{16}CH . \tag{4}
$$
Take the field of §1.3 of dimension the first power of two at least $L/12$. Its size $Q$ satisfies $H^{1/12}\le Q\le (2H)^{1/6}$, so $Q\ge w$, $Q^{16}\ge n$ and $wQ\le H^{1/3}$ for large $H$. Index $n$ different polynomials of degree below 16 by their coefficient digits. Use their graphs on the first $w$ field points in order. The polynomial root bound gives fewer than 16 agreements. Any position is computed from its two indices.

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

We give a local decoding argument related to implicit list decoding of Reed–Muller codes [7,8]. All expectations in this section are **exact short sums divided by their lengths**. Every summation domain has size at most a fixed power of $H$, including any fixed number of products of these domains. A finite union bound here is just a pointwise sum of indicators and a short double sum. We never sum over messages, predictors or lists of polynomials.

### 5.1. Encoding and restrictions to curves

Take $s=\lceil H^{1/10}\rceil$, $m=32$, $h=2m(s-1)$. Let $l_p$ be the first power of two at least $(2d+20)L$, and put $p=2^{l_p}$. Use the field $\mathbb F_p$ from §1.3. Thus $H^{2d+20}\le p\le (2H)^{4d+40}$. A grid index below $s$ denotes the corresponding field word.

The grid $[s]^m$ has more than $b(b+1)$ points for infinite $H$. Assign the bits of the message to the first $b(b+1)$ grid points in lexicographic order and zero to the rest, obtaining values $M_y$ at $y\in[s]^m$. Define $F$ on $\mathbb{F}_p^m$ by
$$
 F(x)=\sum_{y\in[s]^m} M_y
      \prod_{\nu=1}^m\prod_{\substack{0\le l<s\\l\ne y_\nu}}
       \frac{x_\nu-l}{y_\nu-l}\quad\text{in }\mathbb F_p. \tag{6}
$$
The products are computed in the field by short iteration, as is the sum. The value at a grid point is exactly its message bit. The formula requires only individual queries to the message. There is no coded array of all coefficients of $F$.

For $y,A,B\in\mathbb{F}_p^m$ consider
$$
                         C(t)=y+tA+t^2B.
$$
The function $t\mapsto F(C(t))$ is represented by a coded univariate polynomial of degree at most $h$. In fact each summand of (6) after substitution is a product of at most $m(s-1)$ quadratics times a constant. Its coefficient vector uses $O((h+1)\log p)$ bits, at most $H^{1/4}$ for large $H$. One can multiply successively by the quadratics and add these vectors over the grid by short iteration. Each transition computes the new entries individually in the field and packs them into one vector by bounded induction. At each step evaluation agrees with the corresponding partial product or sum, by bounded induction with $t$ as an extra parameter. Two distinct such degree-bounded polynomials agree at at most $h$ field arguments, by induction on the degree and synthetic division at a root. Coefficients for the division fit the same size bound and roots are counted by short sums.

For $v$ an $l_p$-bit word and $u\in\mathbb{F}_p$, set $\chi_v(u)=(-1)^{v\cdot\operatorname{bin}_{l_p}(u)}$, using the binary dot product. For $u\ne u'$, the short average of $\chi_v(u)\chi_v(u')$ over $v$ vanishes by flipping a differing bit.

### 5.2. One anchor recovers all entries

Suppose a fixed bounded predictor $g(x,v)\in\{-1,0,1\}$ satisfies
$$
             \mathbb{E}_{x,v}\,g(x,v)\chi_v(F(x))\ge\epsilon/2,
                        \qquad x\in\mathbb{F}_p^m. \tag{7}
$$
We will recover all the message bits from this predictor and a single choice of $z,B\in\mathbb F_p^m$ and $u=F(z)$ shared by all locations. Here is the decoder for the bit at $y$.

Use $A=z-y-B$, so $C(1)=z$. Search for a unique polynomial $Q$ of degree at most $h$ with
$$
 Q(1)=u,\quad
      \mathbb{E}_{t\ne0,v} g(C(t),v)\chi_v(Q(t))\ge\delta,
                    \qquad \delta=\epsilon/4. \tag{8}
$$
Search over canonical coefficient vectors by bounded quantification. If there is a unique such polynomial, return its value at zero when this is a bit. Use zero as default in every other case.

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
The same uniform pair $(z,B)$ can be used as the sample space for every $y$. Summing the failure indicators over the $b(b+1)$ requested locations gives mean less than one. Thus one pair works for all of them. The decoder uses only $g,z,B,u$, fixed ambient parameters and the requested index. It has no access to the formula for $M$ or an oracle for $F$.

## 6. Proposed additive counting lemma at full length

For each fixed $C,d\ge1$ and bounded predicate $\mathcal A$ on $n\le CH$ bits I claim there is a uniform bounded formula for rationals $p_j(\sigma)$ at $0\le j\le n$, $\sigma$ a suffix of length $n-j$, satisfying
$$
 \begin{split}
 &0\le p_j(\sigma)\le1,\qquad p_0(\sigma)=\mathbf{1}_{\mathcal A}(\sigma),\\
 &\left|p_j(\sigma)-\frac{p_{j-1}(0\sigma)+p_{j-1}(1\sigma)}2\right|
                    \le \epsilon=H^{-d}\qquad (j>0).
 \end{split} \tag{9}
$$
All values have a common polynomially bounded denominator. There is one formula for the entries, with $j,\sigma$ as inputs. There is no coded table of the tree. The lemma is immediate for $n=0$, so suppose $n\ge1$.

### 6.1. From a failed estimate to a short predictor

In either pass use the corresponding $e$ from Section 3 and set $b=2^{20}(C+1)H$. This is a bit length, as in Sections 4–5. For $p,l_p,m$ from Section 5 put $w=(m+1)l_p$. For an implicit message write
$$
          h_M(x,v)=v\cdot\operatorname{bin}_{l_p}(F(x))\pmod 2,
                 \qquad x\in\mathbb F_p^m,\quad v\in\{0,1\}^{l_p}.
$$
Uniform $w$ bits give exactly the uniform distribution on these arguments.

We have $L\le w\le K L$ for some standard $K$ depending on $d$. Take the appropriate design from Section 3. Suppose that for each fixed seed predicate on $t$ bits we already have a uniform tree (1) with $\eta\le H^{-d-10}$. We may take the tree to be exactly constant on any predicate that is everywhere zero or everywhere one, by testing these alternatives with a bounded quantifier. In the first pass we have this hypothesis by exact short sums. In the second we will have it by the first pass with precision exponent $d+10$.

For a seed $r$ define bit $j$ of the output as $h_M(r|_{S_j})$. Let $G_{M,j}(r)$ be the first $j$ bits in order. Although this word may have full length $O(H)$, it is constructed by individually testing its bits and appending them by bounded induction. The tests themselves need no history of preceding output bits. Let $p_j^M(\sigma)$ be the root of the available seed tree for the predicate
$$
                  U_{j,\sigma}(r)=\mathcal A(G_{M,j}(r)\,\sigma).
$$
Use one fixed formula with $j,\sigma$ as parameters, including at $j=0$ where the predicate is constant. The denominator in the first pass can be taken to be $2^t$. In the second it is the denominator provided by the first pass on the seed length, common to all these predicates. Within each pass the relevant lengths depend only on $H,n,d$ and fixed constants.

Suppose (9) fails for $p^M$ at $j,\sigma$. Apply (2) to $S_j$ and the three predicates $U_{j,\sigma},U_{j-1,0\sigma},U_{j-1,1\sigma}$ in that order. Their combined root has absolute value greater than $\epsilon$, and $2t\eta<\epsilon/2$. Thus some fixing of the bits outside $S_j$ gives a discrepancy greater than $\epsilon/2$ in absolute value under exact uniform averaging on the current $w$ bits.

Under this fixing, each earlier output bit is a function of fewer than $e$ of the current $w$ bits. Record its truth table in at most $2^e$ bits. The positions of the overlaps are determined by the design and $j$. For any current input the tables supply the earlier prefix. Compute the two membership bits $A_0,A_1$ by applying $\mathcal A$ to that prefix, a proposed next bit and the suffix $\sigma$. The discrepancy on the current bits is the mean of
$$
                   A_{h_M(x,v)}-(A_0+A_1)/2.
$$
Since this is $(-1)^{h_M}(A_0-A_1)/2$, one of the two predictors $g=\pm(A_0-A_1)$ has correlation greater than $\epsilon$. This gives (7) directly. The outside fixing is no longer needed.

### 6.2. The single decoder

Define the fixed decoder $D(c,i)$ as follows, **before choosing any message formula**. A $b$-bit description $c$ contains fixed slots for the preceding predictor data, including $n$ table slots of $2^e$ bits each, the suffix $\sigma$ padded to $n$ bits, the control indices and the sign. It also contains the two vectors $z,B$ and the single field value $u$ for Section 5.2. By (3) or (4) this takes at most
$$
                      (2^e+1)n+O_{C,d}(\log H)<b
$$
bits. On malformed data use zero. For any well-formed data, the predictor value is computed by the rule of Section 6.1 from the supplied tables and $\mathcal A$ regardless of whether any message could have produced the tables. Apply Section 5.2 with the supplied data to the $b$ bit locations in word $i$ and return that word. It exists by bounded induction appending its individually specified bits. The decoder is total with output in $[2^b]$.

We have proved the following implication for any fixed bounded formula for a message.
$$
 \text{if }p^M\text{ fails (9), then }
       \exists c'<2^b\ \forall i\le b\quad D(c',i)=M_i, \tag{10}
$$
where $M_i$ denotes word $i$. The proof constructs the tables by specifying their bits, using a fixed number of $O(H)$-bit fields. For example, the bit of the table for an earlier position is computed by inserting its overlap assignment into the fixed outside bits and evaluating $h_M$ once. A partial concatenation through any given bit is bounded by $2^b$. The same $(z,B,u)$ from Section 5.2 works for the entire message. The predictor and decoder are the same formulas for every message with the same ambient data.

### 6.3. Order of definitions and the missed change

Now apply the update lemma of Section 4 to **this** $D$. Take the least triple $c,i,w'$ witnessing that the change is impossible, by bounded search with an arbitrary fixed lexicographic convention. Use the message formula
$$
                       M_j=
           \begin{cases}
              w'&j=i,\\
              D(c,j)&j\ne i.
           \end{cases} \tag{11}
$$
This defines entries of the long message, using only parameters of $O(H)$ bits besides the original data. In (6) each bit is queried as needed. By the choice of the triple, the conclusion of (10) is false. Thus $p_j(\sigma)=p^M_j(\sigma)$ satisfies (9) for every $j,\sigma$.

To check the logical dependencies, the decoder uses a predictor which calls the given $\mathcal A$ on strings reconstructed from **supplied table bits**. It does not construct an output of the generator or ask whether the tables are genuine. The new message calls this decoder. The polynomial and generator for that message then use its bits. Finally the previously available seed estimator is applied to $\mathcal A$ on the generator outputs. The proof of (10) is instantiated with this one message formula, without a universal quantifier over formulas or satisfaction predicates. The impossible-change test itself is bounded, including the quantifier over alternate descriptions. There is no requirement that the truth table of $h_M$ fit into an element of the model.

**Completing the two passes.** First instantiate the proof for arbitrary fixed $d$ and $n\le H^{1/3}$, with design (3) and the exact seed trees. This proves (9) at that length for each fixed predicate. For a full length $n\le CH$, build the second decoder with design (4) and define (11) for this decoder. The resulting predicate $U_{j,\sigma}$ of its $t\le H^{1/3}$ seed bits is now a fixed bounded formula. Use the first result for this formula at precision exponent $d+10$, then apply (2) and the rest of the proof for the second pass. In particular the second decoder never calls the first-pass estimator. The first-pass estimator may call the second decoder as part of evaluating its given seed predicate. This direction of dependence makes the construction finite.

For an indicator write $\nu(\mathcal A)=p_n(\emptyset)$ with the empty suffix as argument. Different predicates can have different missed changes. The common recurrence (9) allows the resulting estimates to be compared, as explained next.

## 7. A walk on pairs of binary words

Here and below assume (9). Put $P=a+20$, $L=\lceil\log_2 H\rceil$. We need to mix two sets on a cube of $O(H)$ bits using only $O_P(L)$ random bits. The walk is related to the use of shears in Margulis expanders [6]. The proof below uses successive differences of averages over bits.

### 7.1. Error convention

Use (9) with $\eta=H^{-10P-100}$ in place of $\epsilon$. Write $M(f)$ for an estimate of the mean of a bounded rational test. For $|f|\le H^6$ on a common grid of polynomial denominator $B$, write
$$
 f=-H^6+B^{-1}\sum_{l=1}^{2BH^6}\mathbf1_{\{B(f+H^6)\ge l\}}.
$$
Apply the same linear combination to the indicator trees. This gives exact leaves and one-step error at most $2H^6\eta$. The sums are short, with one formula taking $l$ as parameter and a common denominator by §6. Use the original indicator tree for a set, and write $\mu(A)=M(\mathbf1_A)$. For $[0,1]$-valued tests use the expansion on $[0,1]$ so all nodes stay in that interval.

Here are the precise rules used in working with $M$.

1. If $\sum_i w_i f_i\le b$ pointwise, then $\sum_i w_i M(f_i)\le b+H^9\eta\sum_i|w_i|$. At each suffix take this combination of the tree values. Induction from the leaves adds at most $2H^6\eta\sum_i|w_i|$ per level. There are $O(H)$ levels. The indices may range over a short sum with uniform formulas and common denominators. In particular exact short averages cost only the total weight one.
2. One may estimate in any of the bit orders used below. To interchange adjacent bits, align the sections below these two levels by rule 1, average their four values, then compare the remaining levels. This costs at most $4H^9\eta$. Block interchanges, reversal and interleaving use $O(H^2)$ adjacent swaps. For example, move each successive required bit left into its final place. The intermediate order is specified by the already moved prefix, the next position and the order of the unused bits, whose ranks are short sums. Induct on the swaps with these indices as parameters. A flip of one bit just exchanges two children. More generally one bit may be flipped depending on all the others by putting it first in the averaging order. At each fixed suffix its two leaves are just interchanged or left alone. Thus an XOR shear changing one word by a fixed function of the other preserves means within $H^{14}\eta$, by changing its bits in order. All intermediate tests have fixed formulas.
3. For an exact short block average, take the block first and compare with its exact partial averages. Apply rule 1 above the interface. In particular a section of a set at one fixed block value can be averaged over the remaining bits, then these answers averaged exactly over a short block. This agrees with the joint estimate within $H^{14}\eta$ by rule 2. A constant, a point, or an initial interval in numeric order has its usual density within this error. For the interval, free the low bits first and use the exact length of its intersection with each binary interval at every level.

In §§7.2–7.3 equalities and inequalities between estimates allow additive errors. For clarity, write $\langle f,g\rangle=M(fg)$ and $\|f\|^2=M(f^2)$. Only the elementary rules above and pointwise squares are used. A single use of the rules with bounded total weight costs at most $O(H^{14}\eta)$. In the gap calculation one can allow $H^{30}\eta$ in the conclusion. Indeed the largest expansions are double sums over $O(H)$ differences, there are $O(H)$ bit changes per shear already covered in rule 2, and sums of differences have magnitude $O(H)$. Products of two such sums fit the stated range. In particular there is no factor equal to the number of walk paths. Denominators in each short sum are common, and products use only a fixed number of grid denominators.

### 7.2. Four shears and four flips

Write a vertex as $(x,y)$ with two $r$-bit words, $2\le r=O(H)$. Number bits from $0$ to $r-1$. Put $(T x)_i=x_{i+1}$ with zeros outside the word. Use the four involutions
$$
 A_d(x,y)=(x+T^d y,y),\qquad B_d(x,y)=(x,y+T^d x),\qquad d=1,2,
$$
where $+$ denotes XOR. Also use the four individual flips at indices $r-2,r-1$ of either word. Let $\mathcal S$ be these eight moves, acting on functions by substitution. For $0\le f\le1$ write $g=f-M(f)$, $V(f)=\|g\|^2$. We claim
$$
 V(f)\le 8\sum_{S\in\mathcal S}\|g-Sg\|^2+H^{30}\eta . \tag{12}
$$

Reveal the bits in the order $y_0,x_0,y_1,x_1,\ldots$. Take one tree for $f$ that averages in the reverse order, so its node at a given revealed prefix estimates the mean over the unrevealed bits. Use its root for $M(f)$ here. At each reveal subtract the mean of the two child values from the chosen child value. Call the resulting functions $Y_i,X_i$ for the respective bits. Each depends only on the prefix through that bit and changes sign under flipping that bit. Their sum differs from $g$ pointwise by at most $4rH^6\eta$ by telescoping. Two distinct differences have negligible inner product by flipping the later bit. Thus $V(f)$ equals the sum of their squared norms within the allowed errors. Other choices of mean change the calculation only by rule 2.

Let $I$ be the sum of these squared norms for $i<r-2$ and $J$ the sum for the last two indices. Associate $h_{A_d}=\sum_{i<r-2} X_i$ and $h_{B_d}=\sum_{i<r-2} Y_i$ to the four shears. The key fact is that **all the individual differences in the four functions $S h_S$ are pairwise orthogonal up to the averaging errors**.

* $A_d X_i$ uses $x$ only through $i$ and $y$ only through $i+d$. It is odd under either flip of $x_i$ or $y_{i+d}$. Its last bit in the reveal order is $y_{i+d}$.
* $B_d Y_i$ uses $y$ only through $i$ and $x$ only through $i+d$. It is odd in $y_i$ and $x_{i+d}$. Its last bit is $x_{i+d}$.

For different last bits, flip the later one. For equal last bits the types agree. If the terms are distinct then the two source indices differ. Flip the source bit with the larger index, which the other term does not use. These cancellations apply to each pair of terms under a short double sum.

Consequently, summing over the four shears,
$$
 \Big\|\sum_S S h_S\Big\|^2=2I,\qquad
 \sum_S\langle g,h_S\rangle=\sum_S\|h_S\|^2=2I .
$$
Expand $\|g-\sum_S S h_S\|^2\ge0$. Use $\langle g,S h_S\rangle=\langle Sg,h_S\rangle$ and $2uv\le4u^2+v^2/4$ to get
$$
 2I\le V(f)+2\sum_S\langle g-Sg,h_S\rangle
       \le V(f)+4\sum_S\|g-Sg\|^2+I/2 .
$$
For each boundary difference $Z$ and its flip $F$, $\langle g-Fg,Z\rangle=2\|Z\|^2$. Expanding $\|g-Fg-2Z\|^2\ge0$ gives $4\|Z\|^2\le\|g-Fg\|^2$. Since $V(f)=I+J$, the preceding display gives $V(f)\le 8\sum_{\rm shears}\|g-Sg\|^2+3J$. This proves (12) with the stated slack in the errors.

### 7.3. Short walks

Take a lazy step $K$ with eight identity choices and one of each move, all sixteen choices equally likely. The pointwise identity for the variance of sixteen numbers bounds the square of their average by their average square minus the sum of squared pair differences divided by $16^2$, counting unordered pairs. Keep just the eight identity copies paired with each move. Averaging over vertices, (12) gives
$$
 V(Kf)\le V(f)-\tfrac1{32}\sum_{S\in\mathcal S}\|g-Sg\|^2+O(H^{15}\eta)
          \le (255/256)V(f)+H^{32}\eta . \tag{13}
$$
Indeed $M(Kf)$ differs from $M(f)$ by $O(H^{14}\eta)$, and each transformed square has the same estimate up to this error.

Put $s=256(4P+10)L$. For a fixed indicator $f$, define $f_j$ by the **exact** average of $f$ after a walk of $j\le s$ steps. The $16^j$ paths form a short sum. A prescribed walk is evaluated by the computation in §8.1. Splitting off one move gives $f_{j+1}=Kf_j$ exactly. These functions have one formula with parameter $j$, common denominator $16^s$ and values in $[0,1]$. Thus (13) applies by bounded induction, with no iteration of the operation of forming new formulas. It gives
$$
 V(f_j)\le 2(255/256)^j+256H^{32}\eta,\qquad
 |M(f_j)-M(f)|\le jH^{16}\eta .
$$
The rational power has $O_P(L)$ bits in numerator and denominator. Since $(255/256)^{256}<1/2$, the final variance is below $H^{-4P-5}$.

If two sets $U,V$ undergo pairwise independent uniform $s$-step walks $W,W'$, it follows that
$$
 \operatorname{av}\ \mu(WU\cap W'V)
                    \le \mu(U)\mu(V)+H^{-4P}. \tag{14}
$$
Here and below $\operatorname{av}$ is an exact short average. For a fixed vertex, membership in $WU$ tests $U$ on the reversed walk, which has the same distribution. Independence gives the product of the two walk averages. Pass this short average through $M$ by rule 1. Center both factors and bound the cross term by half the sum of the two variances, using $2uv\le u^2+v^2$. This proves (14) for any fixed formulas, uniformly in parameters.

## 8. Projections that discard one block

Write $u=\lceil L/2\rceil$ and $q=4^u$, so $H\le q\le 4H$. From a pair of words of length $r+u$ delete the bottom $u$ bits of each, meaning indices $0,\ldots,u-1$. Denote this pair of deleted blocks by $c$, a $2u$-bit word. Renumber the remaining bits starting at zero. Apply a walk $W_c$ of §7 to the remaining pair of length $r$. This defines a map to a cube with $q$ times fewer points.

A single label of $O_P(L)$ bits specifies all $q$ walks. The choice below makes every pair of them independent. Put $l=4s$. Take independent uniform strings $a,b$ of lengths $l,l+2u-1$, respectively, and use as the walk word for $c$
$$
                 w_c(j)=a_j+\sum_{i<2u}c_i b_{i+j}\pmod 2,\qquad j<l .
$$
For $c\ne c'$, the difference $w_c+w_{c'}$ is uniform. At the largest differing index $i_0$, the equations in increasing $j$ determine $b_{i_0+j}$ successively after the other bits have been chosen freely. Then $a$ fixes $w_c$ arbitrarily. This is a short bijection with the unused bits as extra coordinates, proving pairwise independence.

### 8.1. Evaluating a long composition

The projection will be repeated $O(H/L)$ times. Its labels fit in $O(H)$ bits, but storing all successive vertices could take order $H^2/L$ bits. The following computation avoids that cost. It also supplies the walk evaluation used in §7.3.

Represent an $r$-bit word $x$ by $\sum_{i<r}x_i Z^{r-1-i}$ over $\mathbb F_2$. Thus $T$ multiplies by $Z$ modulo $Z^r$. The four boundary flips add $1$ or $Z$ to one polynomial. Deleting the bottom $u$ bits reduces both polynomials modulo $Z^{r-u}$. Every subsequent operation respects this reduction. Hence for a prescribed sequence of moves we can perform **all** operations on ordinary binary polynomials without truncation and read the appropriate low coefficients at any requested time. For $O(H)$ moves the degree is bounded by the initial word length plus twice the total number of moves, say $N=O(H)$.

For clarity, we justify how to read those coefficients without iterating on a state of $N$ bits. Use a field $F$ of §1.3 with $Q=2^k>N+2$, choosing the least allowed $k$, so $Q=H^{O(1)}$ as an upper bound. For each $t\in F$ evaluate the starting pair at $Z=t$ and carry out the prescribed operations on two field entries. The state width is $O(\log H)$ and §1.1 applies. For either polynomial $A$ at any time and $0\le i\le N$ the recovery formula is
$$
                 [Z^i]A=\sum_{t\in F^\times}t^{-i}A(t). \tag{15}
$$

Here is a short proof of (15) that avoids a root bound for arbitrary large-degree field polynomials. For $0<e<Q-1$, $t^e$ is a product of fewer than $k$ binary-linear forms with values in $F$, by writing $e$ in binary and using the linearity of the iterated squarings. The field sum over $k$ bits of a product of fewer than $k$ affine forms vanishes. Induct on the number of bits. For one bit this is cancellation of a constant. For the step, add the two restrictions at the last bit. Telescoping between their products replaces one factor at a time by its constant difference. Each resulting term has fewer factors than remaining bits, as required. All lists of forms fit in $O(k^3)$ bits. The term $t=0$ vanishes for $e>0$. Negative exponents on the nonzero elements follow by inversion. Exponent zero gives the field element one since $Q-1$ is odd. Expanding the short double sum now gives (15).

More explicitly, for the induction on the move number assert existence of two binary coefficient strings of the current degree bound whose evaluations at every field point equal the two short computations. The initial strings work. One shear or flip updates the strings by shifts and XOR and preserves all evaluation equalities. At any one time the two coefficient strings occupy $O(H)$ bits, and (15) proves their uniqueness. These strings are witnesses in the bounded induction proving correctness. For each fixed $t$, the iteration in §1.1 carries only the two field values, using $O(\log H)$ bits of state. Formula (15) recovers a requested coefficient without storing a history of coefficient strings.

For example, after shortening a word of length $r$ to $r-u$, the deleted bits are coefficients of degrees $r-u$ through $r-1$. The surviving coefficients retain their degrees. In particular a flip at the new highest index still adds $1$.

For the actual projections the move words depend on the discarded blocks. Supply a tentative list of these blocks, using $2u$ bits per projection. Given this list and the labels all moves are prescribed. Check each proposed block against the coefficients just before its deletion, using (15) and the current word length. Existence follows by bounded induction appending the uniquely determined next block. Earlier checks are unchanged since the computation through each time depends only on the previous choices. Uniqueness follows by the same prefix argument. Thus a single bounded formula evaluates every partial composition and appending a label has exactly the stated action on its output. Reversed walks with given move words use the same evaluation.

### 8.2. The density inequality

Let $B$ be a set in the larger cube. Write $B_c$ for its sections after fixing the deleted bits, $\mu_c=\mu(B_c)$, and $\Pi_\lambda$ for the projection at label $\lambda$. Suppose
$$
                    \mu(\Pi_\lambda B)\le t\qquad\text{for every label }\lambda,
                    \qquad 0\le t\le 2/D,
$$
where $D$ is the least power of four at least $H^P$. Then
$$
                       q\,\mu(B)\le t+H^{4-2P}. \tag{16}
$$

Indeed, $\Pi_\lambda B=\bigcup_c W_c B_c$. Each section has density at most $t+H^{-5P}$, by inclusion and invariance under the walk. Invariance follows by induction on the walk prefix using the fixed formula of §8.1 and the one-move bounds in §7.1. The sum of the section densities agrees with $q\mu(B)$ within $H^{-5P}$.

For any fixed label the union density is at least the sum of the individual densities minus the sum of the pair intersection densities, up to the tree errors. This follows pointwise by the two-term inclusion-exclusion inequality on the short list. Average over labels. Equation (14) bounds each mean intersection by $\mu_c\mu_{c'}+H^{-4P}$. Consequently
$$
 q\mu(B)\le t+q^2\big((t+H^{-5P})^2+H^{-4P}\big)+H^{-5P}.
$$
Here the elementary errors from all section and union comparisons together fit within the last allowance, since $q\le4H$, the walks have $O_P(L)$ steps and $\eta=H^{-10P-100}$. With $t\le 2H^{-P}$ this gives (16). All averages in the proof other than the vertex means are exact short sums. In particular there is no average over the list of labels for an entire composition.

## 9. One induction on target intervals

Let $f:[m]\to[b]$ be the proposed injection. Only $0<b<m$ needs consideration. Take $J$ least with $q^J\ge m$, so
$$
                  q^J<qm,\qquad J=O_C(H/L).
$$
These powers are just binary shifts. For $0\le j\le J$ use a cube $\Omega_j$ of size $Dq^j$, with pairs of words of length $\tfrac12\log_2 D+uj$. Embed $[m]$ as the initial interval of the largest cube in binary numeric order. A map $\pi:\Omega_J\to\Omega_j$ consists of $J-j$ successive projections as above. It is specified by its labels. Their total length is $O_{C,P}(H)$, as is the number of individual moves. The whole family is therefore available by §8.1.

For an interval $I\subseteq[b]$ put $A_I=\{x<m:f(x)\in I\}$. With $E=H^{4-2P}$ we claim that whenever $|I|\le q^j$,
$$
                   \mu(\pi A_I)\le \frac{|I|}{Dq^j}+(2j+1)E
                   \qquad\text{for every such }\pi . \tag{17}
$$
This is bounded induction on $j$. The assertion quantifies over endpoints and label strings. Membership in an image uses a bounded existential over the original $x$. One fixed indicator formula is used at every level. Different descriptions of the same image have estimates agreeing by §7.1.

For $j=0$ the interval is empty or a unit interval. Its inverse image contains at most one element, hence so does the projection. The point estimate gives (17).

Suppose (17) holds at $j$. Split an interval of length at most $q^{j+1}$ into $q$ successive intervals $I_c$ of length at most $q^j$, allowing empty intervals. Fix any projection $\pi$ down to $\Omega_{j+1}$. For $B_c=\pi A_{I_c}$, **every** further one-block projection has density at most
$$
                         t_c=\frac{|I_c|}{Dq^j}+(2j+1)E+H^{-5P}.
$$
This is the induction hypothesis for the extended label string, allowing for the change of formula. Since $D<4H^P$ and $J=O_C(H)$ we have $t_c\le 2/D$. Apply (16) to each $B_c$. The parent image is the union of the $B_c$, so
$$
 \begin{split}
 \mu(\pi A_I)&\le \sum_c\mu(B_c)+H^{-5P}\\
 &\le \frac1q\sum_c (t_c+E)+H^{-5P}\\
 &\le \frac{|I|}{Dq^{j+1}}+(2j+3)E .
 \end{split}
$$
The division by $q$ cancels the number of children. No disjointness of the projected sets is required.

At $j=J$ take $I=[b]$. The projection is the identity and $A_I=[m]$. The interval estimate and (17) imply
$$
                 m\le b+Dq^J(2J+2)E
                   \le b+O_C(H^{6-P})m .
$$
Since $P=a+20$, moving the last term to the left gives (A). For the factor-two statement, any remaining standard finite sizes are handled by finite case analysis on the graph of the formula. Finally §1.2 would give an injection of $9XH$ into $8XH$ if $(X,X^{11}]$ contained no prime for infinite $X$. Taking $a=1,C=2$ contradicts (A). Every standard bound has a standard prime above it. This completes the proposed argument.

**Scope of the revision.** The proof still depends on the uniform averaging trees in §6. The new steps after them are the sign cancellations in (12), coefficient recovery for prescribed moves in (15), and the induction for all partial projections in (17). None of these steps has been machine verified. The argument makes no claim to the exact pigeonhole principle for a one-point surplus.

## References

[1] J. B. Paris, A. J. Wilkie and A. R. Woods. [Provability of the pigeonhole principle and the existence of infinitely many primes](https://www.cs.umd.edu/users/gasarch/TOPICS/provephp.pdf). *Journal of Symbolic Logic* 53 (1988), 1235–1244. See Theorems 9, 10 and 11, and the proof of Theorem 1 for the binary-tree argument.

[2] A. Atserias. [Improved bounds on the Weak Pigeonhole Principle and infinitely many primes from weaker axioms](https://doi.org/10.1016/S0304-3975(02)00394-8). *Theoretical Computer Science* 295 (2003), 27–39.

[3] N. Nisan and A. Wigderson. [Hardness vs randomness](https://doi.org/10.1016/S0022-0000(05)80043-1). *Journal of Computer and System Sciences* 49 (1994), 149–167.

[4] E. Jeřábek. [Approximate counting in bounded arithmetic](https://doi.org/10.2178/jsl/1191333850). *Journal of Symbolic Logic* 72 (2007), 959–993.

[5] E. Jeřábek. [Approximate counting by hashing in bounded arithmetic](https://doi.org/10.2178/jsl/1245158087). *Journal of Symbolic Logic* 74 (2009), 829–860.

[6] J. R. Lee. [On expanders from the action of GL(2,Z)](https://arxiv.org/abs/1301.6296). Background on the Margulis construction and the action of shears.

[7] E. Jeřábek. [Weak pigeonhole principle, and randomized computation](https://users.math.cas.cz/~jerabek/papers/phd.pdf). Doctoral thesis, Charles University, 2005.

[8] M. Sudan, L. Trevisan and S. Vadhan. [Pseudorandom generators without the XOR lemma](https://people.csail.mit.edu/madhu/papers/1999/stv-journ.pdf). *Journal of Computer and System Sciences* 62 (2001), 236–266.

[9] S. R. Buss. [First-order proof theory of arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf). *Handbook of Proof Theory* (1998), Chapter II, especially p. 98 on the bounded graph of exponentiation.
