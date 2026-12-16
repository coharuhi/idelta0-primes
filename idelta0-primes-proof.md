# The relativized weak pigeonhole principle and unbounded primes

Revision 17, 16 December 2026

**Abstract.** We prove the weak pigeonhole principle for a free binary relation in bounded arithmetic. A decoder with a short description cannot realize every one-word change. A change that it misses supplies the message for a pseudorandom generator. Two applications of this construction give approximate averages for bounded predicates that may query the relation. Mixing on pairs of binary words then allows a single induction on target intervals. Specializing the relation to bounded arithmetic formulas gives unbounded primes and the four-square theorem in $I\Delta_0$. We formalize the first-order results in Lean. We discuss the propositional consequences separately.

## The theorems

Let $\mathsf R$ be a new binary predicate. The theory $I\Delta_0(\mathsf R)$ allows this symbol in bounded induction with parameters. The arithmetic terms are unchanged. Write $[m]$ for the interval $0\le i<m$ and put
$$
\begin{aligned}
 T(m,b)&\equiv \forall x<m\ \exists y<b\ \mathsf R(x,y),\\
 C(m,b)&\equiv \exists x,z<m\ \exists y<b\
    (x\ne z\ \land\ \mathsf R(x,y)\ \land\ \mathsf R(z,y)).
\end{aligned}
$$
An input may have several outputs. A collision requires two distinct inputs sharing an output.

**Theorem 1 (doubling).** In $I\Delta_0(\mathsf R)$,
$$
                  \forall b>0\quad (T(2b,b)\ \longrightarrow\ C(2b,b)).
                  \tag{D}
$$

**Theorem 2 (quantitative bound).** For every fixed standard natural number $a$, the theory $I\Delta_0(\mathsf R)$ proves the universal closure of
$$
 X\ge2\ \land\ T(m,b)\ \land\ \neg C(m,b)
 \quad\longrightarrow\quad H^a m\le (H^a+1)b,
 \qquad H=\lfloor\log_2 X\rfloor. \tag{A}
$$
The logarithm abbreviates a bounded graph. The exponent specifies a fixed product term. The size parameter $X$ is independent of $m,b$. Taking $X=4$ and $a=1$ in (A) gives (D), since $4b\le3b$ is impossible for $b>0$.

**Arithmetic specialization.** Each bounded arithmetic formula $\varphi(x,y;\gamma)$ may replace $\mathsf R(x,y)$ in these conclusions. The resulting sentences, universally closed over the parameters $\gamma$, are provable in $I\Delta_0$. In particular, no such formula defines an injection from $[2b]$ into $[b]$ for $b>0$.

**Corollary (primes).** The theory $I\Delta_0$ proves
$$
  \forall x\,\exists p>x\ \mathrm{Prime}(p),\qquad
  \forall x\ge6\ \exists p\le x^{11}\ (p>x\land\mathrm{Prime}(p)).
$$
Here $\mathrm{Prime}(p)$ says that $1<p$ and every divisor of $p$ at most $p$ is $1$ or $p$. Section 1.2 adapts the argument of Paris, Wilkie and Woods [1, Theorem 11]. A gap on $(x,x^{11}]$ gives a compression of $9x\lfloor\log_2 x\rfloor$ objects into $8x\lfloor\log_2 x\rfloor$ slots. Even the fixed precision $H^a=9$ in (A) precludes it.

**Corollary (four squares).** The theory $I\Delta_0$ proves that every natural number is a sum of four squares. Berarducci and Intrigila [10] derived this conclusion with a weak pigeonhole principle. Section 9.5 uses (A) with $H^a=6$ in the modular step, followed by bounded descent.

## Proof map

Fix an arbitrary expansion $(M,\mathsf R)\models I\Delta_0(\mathsf R)$. We allow every interpretation satisfying the expanded induction scheme, including relations with no bounded definition in arithmetic. We never require a number coding the restriction of $\mathsf R$ to a large rectangle.

Assume $T(m,b)$ and $\neg C(m,b)$. For $x<m$ let $f(x)$ be the least $y<b$ related to $x$. More generally, take the least $y\le b$ satisfying
$$
            (y<b\land\mathsf R(x,y))\ \lor\ y=b.
$$
This defines a total function by bounded minimization. The default $b$ is never used on $[m]$. Equality of two selected outputs implies equality of the inputs there. We can therefore work with a bounded graph for an injection. This is the choice made in the formalization.

**Proof strategy.** The proof of (A) ends with an induction on intervals in the target. For an interval of length at most $q^j$, project its inverse image into a cube of size $Dq^j$, where $D$ and $q$ are powers of two chosen once for the proof. Their sizes are polynomial in the logarithm of an auxiliary bound covering both the domain and the requested precision. Bound the density in **every** permitted projection by the interval length divided by $Dq^j$, plus a small error. Going from a child to its parent costs a factor of $q$ in the number of children and gains the same factor in the density estimate. At the root the projection is the identity. Sections 7–9 give this argument, including a direct proof of mixing by four shears and four flips.

**How to audit the proof.** One can first assume the averaging-tree lemma (9) in §6 and read §§7–9. The key checks are the sign cancellations in (12) and the bounded definition of successive projections in §8.1. Then check §§2–6 for (9). The most sensitive dependency is that the decoder in §6.2 must be fixed before the choice of message. The two passes of the generator are separate formula constructions. No arithmetic assertion quantifies over bounded formulas. Section 6.4 gives the formula to be substituted in the interval induction. Section 10 identifies the Lean statements. Section 11 treats the propositional translation.

**Prior work.** Woods [15] studied the use of pigeonhole principles in elementary number theory. Paris, Wilkie and Woods [1, Problem 1 and Corollary 8] asked about unbounded primes in $I\Delta_0$ and obtained a result conditional on the existence of a large power. Atserias [2] weakened the power assumption and improved the tradeoff between proof size and depth for weak pigeonhole. Woods and Cornaros [31] obtained unbounded primes under a different assumption allowing certain sets of primes to be counted. We use the short computations and binary tree argument of [1]. The additional step in §4 is to obtain a missing update for one specified decoder.

Jeřábek [20] used the dual weak pigeonhole principle to obtain hard Boolean functions and formalized the Nisan–Wigderson generator in bounded arithmetic. He developed approximate counting for sets defined by circuits [4] and a further method using hashing [5]. Here the missing update supplies the message needed for two applications of the Nisan–Wigderson generator [3]. We estimate the averages at the nodes of a tree and use the projections of §§7–9 to pass from additive errors to the required inequality.

## 1. Sizes, witnesses and basic operations

**Definitions with the predicate.** Throughout the argument a bounded formula means a fixed $\Delta_0(\mathsf R)$ formula, with arbitrary numerical parameters. A family is given by one formula with additional number arguments. A function used in a bounded formula has a bounded graph and an arithmetic term bound on its values in the relevant range. Substituting it amounts to binding a witness below that bound and asserting the graph. Totality and uniqueness justify this operation, including inside negations. A call to $\mathsf R$ on the resulting arguments is just an atom. The same rules apply to the formulas used in induction. Section 1.2 uses only arithmetic formulas for its reduction.

We use the bounded graph of binary exponentiation and its elementary laws [9, §1.3.1]. Buss traces the underlying definability result to Bennett [16] and its independent development in $I\Delta_0$ to Gaifman and Dimitracopoulos [17]. Available exponents form an initial segment. Bounded maximization gives the logarithm. Powers through $2^{CH}$ exist for each standard integer $C$ because $2^H\le X$ and multiplication may be repeated a fixed number of times. Bits specified by a bounded formula can thus be appended one at a time by bounded induction up to any specified length with this bound. This applies equally when their defining formula queries $\mathsf R$. All implicit constants below are independent of the answers to those queries.

For the asymptotic estimates in §§1–8, take an infinite auxiliary size $X$ and write $H=\lfloor\log_2 X\rfloor$. Compactness gives the corresponding standard thresholds. The application in §9 enlarges this auxiliary size as needed, even for standard finite input intervals. The direct argument of §1.2 needs only $a\ge6$. All exponents on $H$ used in estimates are fixed. Rational power comparisons can be expressed by clearing denominators of exponents. With fixed $\beta<1$ all $O(H^\beta)$-bit codes exist below $X$, and $O(H)$-bit codes exist below a fixed power of $X$.

The short iteration and summation arguments of Paris, Wilkie and Woods [1, Theorems 9 and 10] give the following rules. We spell out why the same constructions work with the free predicate.

* One may iterate a bounded transition on states of at most $O(H^\beta)$ bits for $H^{O(1)}$ steps for any fixed $\beta<1$. Increase $\beta$ slightly to absorb fixed factors. The formula giving the state at a chosen time is bounded and uniform. A code for the whole history is not required.
* One may take sums of $H^{O(1)}$ bounded-definable integers bounded by $X^{O(1)}$. Recurrences, reindexing rectangular double sums of these lengths and ordinary inequalities for the sums follow by bounded induction. For example, to commute two sums, induct on the first upper endpoint, using termwise addition in the second sum. To reindex a short sum by an explicit bijection, insert the indicator of its graph in a double sum and evaluate the singleton fibers in the two orders. The finite Cauchy inequality follows by expanding the double sum of squares $(u_i v_j-u_j v_i)^2$. Signed sums use differences, and rational averages use common denominators with bounds specified in each application.
* A tuple whose total bit length is $O(H^\beta)$ can be built by bounded induction from individually specified entries. This applies also to choosing least witnesses in bounded sets. We shall use binary strings, binary matrices and arithmetic in $\mathbb{F}_2$ with these bounds.

### 1.1. Why the short operations are available

For clarity, here are the coding arguments for the two operations, following [1]. For iteration, increase $\beta$ a little within $(0,1)$ to bound the state width by $H^\beta$. Put $h=\lfloor H^{(1-\beta)/2}\rfloor$. Recording $h+1$ successive states fits below $H$ bits, so induction gives a computation through $h$ steps with a bounded definition. This is uniform in the starting time and state. If computation through $h^i$ steps is available, record the states at the boundaries of at most $h$ blocks of length $h^i$, allowing the last block to be shorter. Check consecutive states using the formula for a block, with the appropriate starting time. Bounded induction constructs the boundary record and proves uniqueness by the block formula. The recurrence follows within a block and at its endpoint. This gives a definition through $h^{i+1}$ steps. Take a fixed standard number of these constructions to reach the required polynomial length. One can give out-of-range transitions a default value.

**The one changing block.** For a sum of bits one can see the recurrence directly. Extend the input $w$ by zeros beyond its length $N\le H^{O(1)}$. For a block $[s,s+L)$ let $P_L(s,t)$ count its ones at positions strictly below $t$. What we need to construct is a bounded graph with initial value zero and
$$
 P_L(s,t+1)=P_L(s,t)+
 \begin{cases}
 w(t)&s\le t<s+L,\\
 0&\text{otherwise}.
 \end{cases}
$$
This formulation lets us use the same cutoff $t$ in every block. For $L=1$ the answer is $w(s)$ if $s<t$ and zero otherwise.

Choose $h=\lfloor H^{1/2}\rfloor$. Given the graph for $L$, define the value for $hL$ by asking for a record of $h+1$ numbers starting with $a_0=0$ and satisfying
$$
         a_{j+1}=a_j+P_L(s+jL,t)\qquad(j<h).
$$
Return $a_h$. At every fixed stage $a_j\le jL$, so the whole record takes $O(h\log H)$ bits. Bounded induction constructs one digit at a time and proves uniqueness. To compare the records at $t$ and $t+1$, observe that at most one child block contains $t$. Up to that block the records agree. At its right boundary and thereafter the second record equals the first plus $w(t)$. This is an induction on $j$ using the displayed recurrence for the children. It proves exactly the same recurrence for their parent, including the case when $t$ lies outside the parent. The initial value follows by adding zeros. A fixed number of stages gives $L\ge N$, and $P_L(0,t)$ gives the desired prefixes.

**Longer summands.** For $N$ entries of at most $b=O(H)$ bits, compute the sum $s_j$ of their $j$th bits by the preceding construction. Starting at $c_0=0$ put
$$
        a_j=(c_j+s_j)\bmod 2,\qquad
        c_{j+1}=\lfloor(c_j+s_j)/2\rfloor.
$$
The carry is at most $N$, so one can find any requested digit by short iteration. Pack the $b$ digits by induction and append the last carry at the high end. To verify the sum recurrence, use the same formula on prefixes of the list. At each bit position $j$, the number given by the bottom $j$ digits plus $2^j c_j$ increases on adding an entry by exactly its bottom $j$ bits, viewed as an integer. This holds by induction on $j$ because the transition to $j+1$ adds $2^j s_j$ to the first number. Taking $j=b$ proves the assertion. This proof includes summands of full bit length even though iterating an arbitrary transition on states of that length has not been justified.

### 1.2. The compression from a prime gap

Here is the prime-gap argument of Paris, Wilkie and Woods [1, Theorem 11] with the slot assignment used in the formalization. Write $\ell(y)=\lfloor\log_2 y\rfloor$ for $y>0$. Assume $a\ge6$ and that there is no prime in $(a,a^{11}]$. Put $H_a=\ell(a)$ and take $a$ rows
$$
                 y_i=a^{10}+i,\qquad 0\le i<a.
$$
Each row gets $9H_a$ input slots, indexed from zero. Every $y_i$ is at most $a^{11}$, and $\ell(y_i)\ge 9H_a$. Thus every prime divisor of a row is at most $a$. We will encode the input slots using the following facts about divisors. All searches have explicit bounds.

**Prime divisors.** The least divisor greater than one of an integer greater than one is prime. For Euclid's lemma suppose $p$ is prime and $p\nmid x$. Consider the least positive multiplier $m$ such that $p\mid mx$. We can search up to $p$, since $p$ itself works. If $p\mid yx$, write $y=qm+r$ with $r<m$. Then $p\mid rx$, so minimality forces $r=0$. Thus $m$ divides every multiplier that works. In particular $m\mid p$, and $m\ne1$, so $m=p$. This proves $p\mid y$.

Call $v$ a $p$-power if it is positive and each of its prime divisors equals $p$. This bounded condition includes one. Each divisor of such a $v$ is a $p$-power. If $v>1$, write $v=pt$ with $t<v$ by taking a prime divisor. Conversely $pt$ is a $p$-power for any $p$-power $t$, by Euclid's lemma. We need two consequences.

* For $p$-powers $u\le v$, we have $u\mid v$. If $1<u$, strip a factor $p$ from both numbers and use induction on $u$. If $u<v$, the quotient is a nontrivial $p$-power and $pu\le v$.
* If $u$ is a $p$-power, $p\nmid x$ and $u\mid xy$, then $u\mid y$. Again use induction on $u$. When $u>1$, Euclid's lemma gives $p\mid y$, and one can cancel $p$.

Both inductions are bounded. In the first, quantify the second power only up to the original $v$, and in the second quantify the last factor only up to the original $y$. The Lean development obtains Euclid's lemma by minimizing a positive residue in `LeastResidue.lean` and proves the two consequences in `PowerOrder.lean`.

**Assigning slots without a factorization list.** For $y>0$, let $M_y(p)$ be the largest divisor of $y$ all of whose prime divisors are strictly less than $p$. The number one is eligible. If $u$ is a $p$-power dividing $y$, then $M_y(p)u\mid y$ by the second consequence above. For a prime $p$ and a $p$-power $v$ with $pv\mid y$, put $M=M_y(p)$ and use the interval
$$
                     [\ell(Mv),\ell(Mpv)).
$$
For fixed $p$ these intervals are ordered by $v$ since $v<v'$ implies $pv\le v'$. If $p<q$, every prime divisor of $Mpv$ is below $q$, so $Mpv\le M_y(q)$. Hence intervals belonging to different primes are ordered as well.

To cover a position $j<\ell(y)$, take the least $p\le y$ such that some $z\mid y$ with $\ell(z)>j$ has all prime divisors at most $p$. The choice $p=y$ is available. Since $z>1$, minimality forces $p$ to be a prime divisor of $z$ and $\ell(M_y(p))\le j$. Take the largest $p$-power $u\mid z$. The quotient $z/u$ has no prime divisor equal to $p$, since otherwise $pu\mid z$. Hence $z/u\le M_y(p)$, giving $\ell(M_y(p)u)>j$. Now choose the least $p$-power $u'\mid y$ with $\ell(M_y(p)u')>j$. We have $u'=pv$ and $\ell(M_y(p)v)\le j$. This proves the coverage using only bounded extrema.

Write $j=\ell(Mv)+h$. The inequalities
$$
                 \ell(s)+\ell(t)\le\ell(st)\le\ell(s)+\ell(t)+1
$$
for positive $s,t$ give $0\le h\le\ell(p)$. To carry this triple $(p,v,h)$ to **any** positive $d$ divisible by $pv$, assign it the output slot
$$
                     2\ell(M_d(p)v)+h .
$$
This lies below $2\ell(M_d(p)pv)$ since $h\le\ell(p)<2\ell(p)$. The doubled intervals are disjoint by the same ordering argument. Thus for each $d$ the slot recovers the triple and is below $2\ell(d)$. This is the reason for doubling. Changing the preceding divisor can change the width of the logarithmic interval by one. See `slot_cover` and `prime_slot_injective`.

**Distinguished rows.** For each prime $p\le a$, take the least index $k_p<a$ such that $u\mid y_{k_p}$ whenever $u$ is a $p$-power dividing some $y_i$. Such a row exists by maximizing $u\le a^{10}+a$ over these divisors and using the divisibility ordering. A row is marked if it equals some $k_p$.

* A marked row sends its entire block to the block indexed by any witnessing prime. Give the prime 2 index zero, and give each odd prime $2c+1$ index $c$. These indices are distinct and at most $\lfloor a/2\rfloor$. The index recovers the prime, which recovers the row, and the within-block position is unchanged.
* In an unmarked row $i$, use the triple $(p,v,h)$ for its input slot. Write $u=pv$ and $k=k_p$. Both $y_i$ and $y_k$ are divisible by $u$, and $i\ne k$. Put $T=u(\lfloor a/u\rfloor+1)>a$ and take
$$
        d=\begin{cases}
            i-k & i>k,\\
            T+i-k & i<k .
           \end{cases}
$$
  In both cases $d$ is a positive multiple of $u$ and $d\le a$. In the second case $k-i\ge u$, so $d\le T-u\le a$. Use the separate block indexed by $d-1$ of width $2H_a$ and the transported slot for $d$. From this output recover $(p,v,h)$, hence $u,k,T$. The sum $k+d$ is either $i<a$ or $T+i>a$, recovering $i$ uniquely. The original position is then $\ell(M_{y_i}(p)v)+h$.

The target length is at most
$$
       (\lfloor a/2\rfloor+1)9H_a+a(2H_a)\le 8aH_a ,
$$
where the last inequality uses $a\ge6$. The relation just described is bounded, total and has disjoint output sets for distinct inputs. Choosing the least output gives a bounded-definable injection $[9aH_a]\to[8aH_a]$. The Lean theorem `prime_gap_compression` gives exactly this implication. In fact **doubling alone suffices** here. Put $n=aH_a$. Taking the Cartesian square of the injection three times amounts to applying it to each coordinate of an eight-tuple. Coding the tuples in bases $9n$ and $8n$ respectively gives a bounded injection
$$
                   [(9n)^8]\longrightarrow [(8n)^8].
$$
Only eight divisions with remainder are needed to recover the digits of either code. Since $9^8>2\cdot8^8$, even the first $2(8n)^8$ inputs contradict (D) for the resulting bounded arithmetic relation. Thus every $a\ge6$ admits a prime $p$ with $a<p\le a^{11}$. Section 9.4 gives the direct deduction from (A) used in Lean.

### 1.3. Binary fields for short computations

We use a tower of quadratic extensions from Cantor's construction [18]. The choice of constants and the binary basis appear explicitly in Li, Chen, Kuo, Cheng and Yang [19, Definition 2.1 and the example following it]. We give the multiplication certificates needed for bounded induction.

For a power of two $k=O(\log H)$ we use $k$-bit words, with XOR as addition. At every level of size $q$ we maintain that the word $c=q/2$ lies outside the image of $x\mapsto x^2+x$. This holds in $\mathbb F_2$. Adjoin $T$ with $T^2=T+c$ and represent $a+bT$ by the integer $a+qb$. For a nonzero pair the norm $a(a+b)+cb^2$ is nonzero. If $b=0$ this follows from $a\ne0$, and otherwise a zero norm would give $(a/b)^2+a/b=c$. Multiplication by the conjugate $a+b(T+1)$ and division by the norm therefore give an inverse.

The invariant propagates because
$$
 (a+bT)^2+(a+bT)=(a^2+a+cb^2)+(b^2+b)T.
$$
The coefficient of $T$ cannot equal $c$. Thus $cT$, represented by $q^2/2$, is a missing value at the next level. The top bit supplies the constant at every doubling.

**Bounded multiplication.** Use a list of claims $(q,x,y,z)$ that $xy=z$ in the field of size $q$, with all three entries below $q$. At size two check the product directly. For a claim at size $q^2$, with $q>1$, split the inputs into $a+bT$ and $a'+b'T$ by quotient and remainder. Require the list to contain the five claims at size $q$ for
$$
 aa',\quad ab',\quad ba',\quad d=bb',\quad (q/2)d .
$$
The output coordinates must be $aa'+(q/2)d$ and $ab'+ba'+d$, with field additions. Every record must pass its local check. The records may appear in any order. Bounded induction on the alphabet size proves uniqueness of the result across any two such lists, since every premise uses a strictly smaller alphabet.

For $k$-bit inputs it suffices to allow $k^3$ records. The base case uses one and a doubling takes at most $1+5(k/2)^3\le k^3$ by concatenating the five lists and adding the conclusion. Each record fits in $4(k+1)$ bits, including the alphabet size. Thus the entire certificate has at most $4(k+1)k^3$ bits. This bound supplies all the witnesses for bounded induction on the widths through $k$, including nonstandard widths. The induction proves existence and the field laws using the quadratic calculation above. Inversion of a nonzero word is a bounded search for a word with product one. Finite sums and products in these fields use §1.1.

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

We use the small-intersection designs of the Nisan–Wigderson generator [3], which builds on Nisan's generator for constant-depth circuits [30]. For their role in bounded arithmetic see Jeřábek [7, §4.2]. The intersection bounds below control the length of the tables used in §6.2.

Let $w$ be an integer with $L\le w\le K L$ for a fixed positive integer $K$. A design consists of $n$ ordered sets $S_j$ of $w$ positions in a seed of length $t$. Write $e$ for a strict upper bound on the intersection sizes of different sets. The two designs have different tradeoffs. In both of them the required table space $n2^e$ will be $O(H)$.

**First pass.** For $1\le n\le H^{1/3}$ we can use
$$
                  e=\lfloor L/4\rfloor,\qquad t=O_K(L),
                  \qquad n2^e\le H^{2/3}. \tag{3}
$$
Put $Q=48K$. Use the rectangle $[w]\times[Q]$ as the seed positions, so $t=wQ\le48K^2L$. Each word in $[Q]^w$ gives a set by taking its graph, ordered by the first coordinate. We build $n$ words successively. Intersections of their graphs count agreements.

**Choosing one symbol at a time.** While writing a new word, give each earlier word weight $4^a$, where $a$ is the number of agreements with the prefix written so far. Partition the earlier words by their symbol in the next position. If the total weight is $W$, some class has weight at most $W/Q$, allowing empty classes. Choose its symbol. Only the weights in that class quadruple, so the total increases by at most $3W/Q$.

The total at most doubles in any block of at most $8K$ positions. To see this, write $V$ and $V'$ for the totals at its start and end. The total never decreases, so each increase is at most $3V'/Q$. Hence
$$
                  V'-V\le 8K\cdot 3V'/Q=V'/2 .
$$
The initial total is at most $n$, and there are at most $\lceil L/8\rceil$ blocks. Thus the final total is at most $n2^{\lceil L/8\rceil}<4^e$. The strict inequality follows by cubing, since $n^3\le H\le 2^L$ and $L+3\lceil L/8\rceil<6\lfloor L/4\rfloor$ for large $L$. A single earlier word with $e$ agreements would already contribute $4^e$, a contradiction.

All weights are bounded by $4^w=H^{O_K(1)}$, and computing a class weight uses a short sum. A list of all $n$ words takes $O_K(H^{1/3}L)$ bits. Bounded induction constructs each prefix and then the list, choosing the least eligible symbol at each step. Finally $n2^e\le H^{1/3}(2H)^{1/4}<H^{2/3}$.

**Second pass.** For $1\le n\le CH$, with $C$ fixed, we can use
$$
                    e=4,\qquad t\le H^{1/3},\qquad n2^e\le 16CH . \tag{4}
$$
Put $v=2^{\lfloor L/4\rfloor}$ and $B=2Cv$. Then $v^4\le 2H$ and $B^4\ge CH$. Read the row number in base $B$ as four digits $a,b,c,d$, and take the graph of the integer polynomial
$$
                 a+x(b+x(c+xd)),\qquad 0\le x<w.
$$
Each value lies below $Bw^3$ since $1+x+x^2+x^3\le (x+1)^3\le w^3$. Thus the seed has length $t=Bw^4=O_{C,K}(H^{1/4}L^4)\le H^{1/3}$. Four agreements force equality of all four coefficients. Indeed, subtract the two cubics. If their difference vanishes at $u$, it factors over the integers by $x-u$ using the difference-of-powers identity. At each other root the remaining factor must vanish by cancellation. Three such divisions leave a constant vanishing at the fourth point. These fixed-degree identities use signed differences of bounded numbers. Four ordered agreement positions can be extracted from an agreement count of at least four by bounded search.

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

The decoder adapts the method of Sudan, Trevisan and Vadhan [8] for implicit list decoding of Reed–Muller codes. In particular, they use the value at one random point to select a candidate on a line. See also Jeřábek [7, §4.3.4] for list decoding in bounded arithmetic. Here we use quadratic curves, score candidates by correlation with a binary Hadamard encoding, and choose one anchor and one quadratic coefficient for all requested locations. All expectations in this section are **exact short sums divided by their lengths**. Every summation domain has size at most a fixed power of $H$, including any fixed number of products of these domains. A finite union bound here is just a pointwise sum of indicators and a short double sum. We never sum over the space of messages, predictors or polynomial codes. The list used below has at most one entry per nonzero field parameter.

### 5.1. Encoding and restrictions to curves

Take $s=\lceil H^{1/10}\rceil$, $m=32$, $h=2m(s-1)$. Let $l_p$ be the first power of two at least $(2d+20)L$, and put $p=2^{l_p}$. Use the field $\mathbb F_p$ from §1.3. Thus $H^{2d+20}\le p\le (2H)^{4d+40}$. A grid index below $s$ denotes the corresponding field word.

The grid $[s]^m$ has more than $b(b+1)$ points for infinite $H$. Assign the bits of the message to the first $b(b+1)$ grid points in increasing base-$s$ index order (first coordinate least significant) and zero to the rest, obtaining values $M_y$ at $y\in[s]^m$. Define $F$ on $\mathbb{F}_p^m$ by
$$
 F(x)=\sum_{y\in[s]^m} M_y
      \prod_{\nu=1}^m\prod_{\substack{0\le l<s\\l\ne y_\nu}}
       \frac{x_\nu-l}{y_\nu-l}\quad\text{in }\mathbb F_p. \tag{6}
$$
For a direct implementation set $F_0(j,x)$ equal to the message bit at index $j$, with zero outside the message. With coordinates numbered from one, put
$$
 F_{k+1}(j,x)=\sum_{i<s} F_k(js+i,x)
          \prod_{\ell<s,\ \ell\ne i} \frac{x_{k+1}-\ell}{i-\ell}.
$$
At a grid digit the product is one if the digit is $i$ and zero otherwise. Thus $F_m(0,x)=F(x)$ gives the required bit at each grid point. Each step uses the formula for $F_k$ on individual inputs. There are exactly 32 steps in the formula construction. There is no coded array of all coefficients of $F$.

For $y,A,B\in\mathbb{F}_p^m$ consider
$$
                         C(t)=y+tA+t^2B.
$$
The function $t\mapsto F(C(t))$ is represented by a coded univariate polynomial of degree at most $h$. More precisely, $F_k(j,C(t))$ has degree at most $2k(s-1)$. Each product at the next step introduces $s-1$ factors, each of degree at most two, and the sum over $i$ preserves the bound. Its coefficient vector uses $O((h+1)\log p)$ bits, at most $H^{1/4}$ for large $H$. One can multiply successively by the quadratics and add these vectors over the grid by short iteration. Each transition computes the new entries individually in the field and packs them into one vector by bounded induction. At each step evaluation agrees with the corresponding partial product or sum, by bounded induction with $t$ as an extra parameter.

**Agreement bound.** Use canonical codes with $h+1$ slots in descending order, allowing leading zeroes. For coefficients $a_0,\ldots,a_h$ and a point $t$, form the Horner trace $v_0=0$, $v_{i+1}=a_i+tv_i$. Its last entry is $P(t)$. The entries $v_1,\ldots,v_h$ code the quotient $R$ in
$$
                        P(x)=P(t)+(x+t)R(x).
$$
Induction on the processed prefix proves the same identity at every stage, using the corresponding prefix of the quotient. If two distinct codes agree at $t$, their quotients are distinct, since the quotient and the common last entry recover the entire trace and hence each $a_i$. The quotients agree at every other agreement point by cancellation. Bounded induction on $h$ now constructs a list of at most $h$ slots covering all agreements. In the successor case with an agreement, append one such $t$ to a cover for the two quotients. The empty case and distinct constants need no entries. At every smaller degree use the original code bound. A short union bound on singleton sets gives at most $h$ agreements, even if the cover repeats entries.

For field words $u,v$ let $\lambda$ read the least significant bit, and define
$$
                    \chi_v(u)=(-1)^{\lambda(uv)}.
$$
Here $uv$ is a field product. The bit $\lambda$ is additive over $\mathbb F_2$ because field addition is XOR. If $u\ne u'$, then $v\mapsto (u+u')v$ is a bijection. Exactly $p/2$ of the products have bit zero, indexed by the even words $2i$ for $i<p/2$. Consequently the short average of $\chi_v(u)\chi_v(u')$ vanishes. For polynomials agreeing at $r$ nonzero arguments, the number $U$ of matching signs on $(t\ne0,v)$ therefore satisfies $2U=(p-1)p+pr$.

### 5.2. One anchor recovers all entries

Suppose a fixed bounded predictor $g(x,v)\in\{-1,0,1\}$ satisfies
$$
             \mathbb{E}_{x,v}\,g(x,v)\chi_v(F(x))>\epsilon,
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

To prove this works, fix $y$ and initially take $A,B$ independent and uniform. For distinct nonzero $t,t'$ the two points $C(t),C(t')$ are independent uniform field vectors. Given their values $x,x'$, set $z=(x-y)/t$ and $z'=(x'-y)/t'$. Then $B=(z+z')/(t+t')$ and $A=z+tB$ coordinatewise. This gives a bounded inverse on the packed pair of vectors. The mean over $t\ne0$ of
$$
                 \mathbb{E}_v\, g(C(t),v)\chi_v(F(C(t)))
$$
therefore has expectation greater than $\epsilon$. Here is the integer form of the second moment calculation used in Lean. Set $R=p^m$, $n=p-1$ and $D=1/\delta=4H^d$ in this calculation. Write $g=\mathbf1_G-\mathbf1_{G'}$, allowing overlap. Define
$$
   w(x)=p+\sum_v g(x,v)\chi_v(F(x)), \qquad
   W=\sum_{x<R}w(x), \qquad
   U_{q,t}=R\,w(C_q(t)), \qquad Z_q=\sum_{t\ne0} U_{q,t},
$$
where $q$ indexes the $R^2$ choices of $(A,B)$. The shift by $p$ makes $0\le w(x)\le 2p$. Each column has sum $R^2 W$, and two distinct columns have inner product $R^2 W^2$. Expanding the square and bounding the diagonal terms by their maxima gives
$$
   \sum_q Z_q=R^2 nW,\qquad
   \sum_q Z_q^2\le R^2(nW)^2+nR^2(2Rp)^2.
$$
By (7), $DW\ge DRp+2Rp$. If the true restriction $P(t)=F(C_q(t))$ fails (8), then $DZ_q\le DnRp+nRp$, so $DZ_q+nRp\le DnW$. On such a row,
$$
     (nRp)^2+2D^2 nW Z_q\le D^2(Z_q^2+(nW)^2).
$$
On every other row the inequality holds with the first term removed. Summing and cancelling the common terms bounds the fraction of failures by $4D^2/n$. We allow $8D^2/n$ below. Every sum is short. No signed element of the arithmetic model is needed.

We must also eliminate competitors. For a fixed curve call $c\in\mathbb{F}_p^\times$ bad if some $Q\ne P$ of degree at most $h$ passes the score test and satisfies $Q(c)=P(c)$. Let $N$ be the number of bad $c$, a short sum. If $N>0$, select the least such $Q_c$ at each bad $c$. The same polynomial can occur at most $h$ times by the root bound. For $f_Q(t,v)=\chi_v(Q(t))$, distinct polynomials have inner product at most $h/(p-1)$ on $(t\ne0,v)$. By squaring the mean correlation and applying the finite Cauchy inequality,
$$
 \delta^2\le
 \mathbb{E}_{t\ne0,v}
      \left(\frac1N\sum_{c\ {\rm bad}} f_{Q_c}(t,v)\right)^2
 \le \frac hN+\frac h{p-1}.
$$
The equal pairs contribute at most $Nh$ before division by $N^2$. No enumeration of all high-scoring polynomials is needed. For the integer calculation, let $M=pn$ and let $u_i,v_i$ count the selected positive and negative signs at test $i$. Put $S=\sum_i(u_i^2+v_i^2)$. Counting ordered pairs of matching signs by columns gives
$$
   2S\le N\bigl(N(M+ph)+Mh\bigr).
$$
For each fixed column the extra term $Mh$ covers all repetitions of its polynomial. Let $a_i,b_i$ count the positive and negative test events, so that $D\sum_i b_i+MN\le D\sum_i a_i$. Either $a_i=b_i$ or the two counts equal $u_i,v_i$ in some order. Expanding a square in each case gives
$$
  2DN a_i+D^2N^2\le 2DN b_i+2D^2(u_i^2+v_i^2)+N^2 .
$$
Summing yields $MN^2\le D^2N(Nph+Mh)$. Since $2hD^2\le n$, cancellation for $N>0$ gives $N\le 2hD^2$. The conclusion also holds for $N=0$.

For random $A,B$, the probability that the parameter **$c=1$** is bad equals the expected fraction of bad nonzero $c$. Indeed the change $(A,B)\mapsto(cA,c^2B)$ is a bijection for each nonzero $c$. It takes the curve to $C(ct)$, and $Q(t)\mapsto Q(ct)$ preserves the score and carries agreement at $c$ to agreement at one. Thus the probability of a competitor at one is at most $2h/((p-1)\delta^2)$.

Combining the bounds, the error probability at this $y$ for a uniform pair $(z,B)=(y+A+B,B)$ and correct anchor value is at most
$$
        \frac{(8+2h)D^2}{p-1}\le H^{-12}.
$$
Indeed $h<H$ and $H\ge 2$ give $128+32h<H^8$, and $p\ge H^{2d+20}$. The same uniform pair $(z,B)$ can be used as the sample space for every $y$. Summing the failure indicators over the $b(b+1)$ requested locations gives mean less than one. Thus one pair works for all of them. The decoder uses only $g,z,B,u$, fixed ambient parameters and the requested index. It has no access to the formula for $M$ or an oracle for $F$.

## 6. Additive counting at full length

For each fixed $C,d\ge1$ and bounded predicate $\mathcal A$ on $n\le CH$ bits, we construct a uniform bounded formula for rationals $p_j(\sigma)$ at $0\le j\le n$, $\sigma$ a suffix of length $n-j$, satisfying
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
          h_M(x,v)=\lambda(vF(x)),
                 \qquad x\in\mathbb F_p^m,\quad v\in\{0,1\}^{l_p}.
$$
Uniform $w$ bits give exactly the uniform distribution on these arguments. The low $ml_p$ bits encode $x$ and the remaining bits encode $v$. Thus $(-1)^{h_M(x,v)}=\chi_v(F(x))$ with the pairing of §5.1.

We have $L\le w\le K L$ for some standard $K$ depending on $d$. Take the appropriate design from Section 3. Suppose that for each fixed seed predicate on $t$ bits we already have a uniform tree (1) with $\eta\le H^{-d-10}$. We may take the tree to be exactly constant on any predicate that is everywhere zero or everywhere one, by testing these alternatives with a bounded quantifier. In the first pass we have this hypothesis by exact short sums. In the second we will have it by the first pass with precision exponent $d+10$.

We now apply the Nisan–Wigderson construction [3,20]. Its reconstruction argument fixes the seed bits outside one design set and records the effects of earlier sets in small tables. Here a failed averaging identity at one node identifies the relevant set.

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

Define the fixed decoder $D(c,i)$ **before choosing any message formula**. Store $n$ tables of $2^e$ bits, two ordered suffix words padded to length $n$, and the position. The order of the two words records the sign of the difference of the two tests. Store also the two vectors $z,B$ and the single field value $u$ from §5.2. In the second pass (4) gives the bound
$$
                      18n+O_{C,d}(\log H)<b
$$
bits. In the first pass the tables take at most $H^{2/3}$ bits by (3). When this pass estimates a family of seed tests for the second pass, include the family index $(j,\sigma)$ in the description. This costs at most $CH+O_C(\log H)$ additional bits. The common budget $b$ covers both cases. On malformed data use zero. For any well-formed data, the predictor value is computed by the rule of Section 6.1 from the supplied tables and $\mathcal A$ regardless of whether any message could have produced the tables. Apply Section 5.2 with the supplied data to the $b$ bit locations in word $i$ and return that word. It exists by bounded induction appending its individually specified bits. The decoder is total with output in $[2^b]$.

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

**Completing the two passes.** First instantiate the proof for arbitrary fixed $d$ and $n\le H^{1/3}$, with design (3) and the exact seed trees. This proves (9) at that length for each fixed predicate. For a full length $n\le CH$, build the second decoder with design (4) and define (11) for this decoder. The resulting predicate $U_{j,\sigma}$ of its $t\le H^{1/3}$ seed bits is now a fixed bounded formula. Treat the tests indexed by $(j,\sigma)$ as a single family. In the first-pass contradiction a failure for any member supplies its index in the predictor description, so a single missed change works for the whole family. Use the first result for this family at precision exponent $d+10$, then apply (2) and the rest of the proof for the second pass. In particular the second decoder never calls the first-pass estimator. The first-pass estimator may call the second decoder as part of evaluating its given seed predicate. This direction of dependence makes the construction finite.

### 6.4. The formula used in induction

It is useful to expand the two generators at a single node. Let $G^{\rm out}_j$ be the prefix generator of the full-length pass, with its message already fixed. Put $\theta=(\gamma,n,j,\sigma)$, where $\gamma$ includes the parameters of $\mathcal A$. The seed test is
$$
   U_\theta(r)=\mathcal A(G^{\rm out}_j(r)\,\sigma;\gamma).
$$
Use the short-output construction for this family. Write $G^{\rm in}_\theta$ for its output at the full seed-test length and $t_0$ for its seed length. The root used at $(j,\sigma)$ is the exact short-seed average
$$
 \frac{1}{2^{t_0}}\sum_{r'<2^{t_0}}
 \mathbf{1}_{\mathcal A}\bigl(G^{\rm out}_j(G^{\rm in}_\theta(r'))\,\sigma;\gamma\bigr).
 \tag{9a}
$$
At $j=0$ the prefix is empty and all summands agree. At higher levels reconstruction supplies the error estimate in (9). The common denominator is independent of the predicate's answers.

Here is the bounded test at the only step that might appear to require quantification over messages. With $B=2^b$, the triple $(c,i,v)$ specifies an impossible change precisely when
$$
 \forall c'<B\ \bigl(D(c',i)\ne v\ \lor\
          \exists k\le b\ (k\ne i\land D(c',k)\ne D(c,k))\bigr).
$$
To select the first such triple, exclude all earlier triples under the same three bounds $B,b+1,B$. Substitute this test into (11) for the outer message, form the outer generator, and only then form $U_\theta$. The inner decoder may now call $U_\theta$ on a seed supplied by its tables. After fixing this decoder one inserts its own least-triple test. Every function call in (9a) can be replaced by a bounded graph in this order. The sum is short by the first design. No list of missed changes for all suffixes is needed.

**Suffixes and parameters.** A tree can first be defined on full words $y<2^n$. At level $j$ replace the low $j$ bits of $y$ by zero before querying the tree. Forcing bit $j$ in this representative at level $j+1$ gives precisely the two representatives needed at level $j$. Thus the values depend only on the suffix. For a family $\mathcal A_t(y)$ with $t<2^k$ and $n+k\le CH$, apply (9) once to the predicate on $y+2^n t$ and keep the high $k$ bits fixed for the first $n$ levels. This gives one bounded graph for all parameters and a common denominator. The Lean theorems are `suffix_counting` and `uniform_counting` in `Relativized/Supply.lean`. Their conclusions concern arbitrary models, with a standard cutoff depending on the standard constants. They make no assertion about the existence of an internal code for the entire tree.

For an indicator write $\nu(\mathcal A)=p_n(\emptyset)$ with the empty suffix as argument. Different predicates can have different missed changes. The common recurrence (9) allows the resulting estimates to be compared, as explained next.

## 7. A walk on pairs of binary words

We use (9) throughout this section. Put $P=a+20$, $L=\lceil\log_2 H\rceil$. We need to mix two sets on a cube of $O(H)$ bits using only $O_P(L)$ random bits. The use of shears and translations is motivated by the expanders of Margulis [21] and Gabber and Galil [22]. See Lee [6] for the action of integer matrices. Our moves act on binary words by shifted XOR and bit flips. We prove the gap for these moves using successive differences of averages over bits.

### 7.1. Error convention

Use (9) with $\eta=H^{-10P-100}$ in place of $\epsilon$. Write $M(f)$ for an estimate of the mean of a bounded rational test. For $|f|\le H^6$ on a common grid of polynomial denominator $B$, write
$$
 f=-H^6+B^{-1}\sum_{l=1}^{2BH^6}\mathbf1_{\{B(f+H^6)\ge l\}}.
$$
Apply the same linear combination to the indicator trees. This gives exact leaves and one-step error at most $2H^6\eta$. The sums are short, with one formula taking $l$ as parameter and a common denominator by §6. Use the original indicator tree for a set, and write $\mu(A)=M(\mathbf1_A)$. For $[0,1]$-valued tests use the expansion on $[0,1]$ so all nodes stay in that interval.

Here are the precise rules used in working with $M$.

1. If $\sum_i w_i f_i\le b$ pointwise, then $\sum_i w_i M(f_i)\le b+H^9\eta\sum_i|w_i|$. At each suffix take this combination of the tree values. Induction from the leaves adds at most $2H^6\eta\sum_i|w_i|$ per level. There are $O(H)$ levels. The indices may range over a short sum with uniform formulas and common denominators. In particular exact short averages cost only the total weight one.
2. **XOR pairs.** Write $T_a y=y\oplus a$. Precomposing a tree by $T_a$ at every level gives a tree for the translated test with exactly the same error. At a given bit the two children either keep their order or exchange places. For suffix trees the root is unchanged. Suppose that
   $$
       f(y)+f(T_a y)=g(y)+g(T_a y)\qquad\text{for all }y .
   $$
   Add each tree to its translate, apply rule 1 in both directions, and cancel the factor two. If the per-step errors of the original trees are $e_f,e_g$, this bounds the root difference by $n(e_f+e_g)$. For instance, take $a$ with ones in positions $i,j$. Swapping these two bits fixes a word when its bits agree and sends it to $T_a y$ otherwise. This handles arbitrary transpositions in one comparison. A single bit can also be toggled conditionally on the other bits, since the decision is constant on its pair.

   In particular an XOR shear changing one word by a fixed function of the other is a succession of at most $n$ such toggles. The map after $s$ toggles has a single formula with parameter $s$, since the control word never changes. Apply the family result to these tests and induct on the roots. Including comparisons with independently chosen endpoint trees, the error for indicators is at most $2n(n+2)\eta$. The same proof works with a common grid by including the threshold in the parameter. For a change of bit order, prescribe the successive transpositions by placing each required bit in its final position. The intermediate lists can equally be described by a moved prefix and the ranks of the remaining bits, computed by short sums. The $O(n^2)$ comparison costs fit within $H^{14}\eta$ for the indicated range of tests.

3. **Short blocks.** For a block of $k$ specified positions with $K=2^k$ short, write $m(t)$ for the word inserting the bits of $t$ in those positions, zero elsewhere. Let $R_t y$ replace the bits of $y$ in those positions by $t$. For each $y$,
   $$
        \sum_{t<K} f(y\oplus m(t))=\sum_{t<K} f(R_t y).
   $$
   Both sides enumerate the same subcube. The reindexing graph is bounded and bijective, by reading the designated bits or the differences from the original bits. Sum the translated trees on the left and the section trees on the right, and apply rule 1. Dividing by $K$ costs no factor in the error. This gives an exact short average of estimates for the sections, with unused bits retained as dummy arguments. When comparing dimensions, a smaller tree extends across dummy positions by copying its values at the extra levels, with the bits in the corresponding order. For an initial interval $[a]$ the running count through $x$ is $\min(x,a)$. More generally a boundedly defined running count gives an exact tree, by taking differences on dyadic intervals as in §2. Comparing with this tree gives error at most $n\eta$ for an indicator, in particular for a point or an initial interval.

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

**Integer form of the cancellation.** In the implementation, position $2r-(2i+b+1)$ holds bit $i$ of lane $b$, with $b=0$ for $y$ and $b=1$ for $x$. This makes the usual low-bit-first averaging order the reverse of the reveal order. For a numerator tree $R$, let $F_j$ flip position $j$. Use $R_j(z)$ and $R_j(F_jz)$ as the two components of the signed difference, with a factor of two in the denominator. The recurrence implies
$$
 \left|\sum_{j<n}\big(R_j(z)-R_j(F_jz)\big)-2\big(R_0(z)-R_n(0)\big)\right|
 \le 2n e
$$
when the one-step error in numerator units is $e$. This follows by adding the two-child inequalities and cancelling the shifted sum.

For any two signed terms $P_i-Q_i,P_j-Q_j$ with a cancelling bit, the nonnegative tests $P_iP_j+Q_iQ_j$ and $P_iQ_j+Q_iP_j$ have equal sums on the pairs defined by that flip. Apply the XOR comparison. If there are $k$ terms, the total discrepancy after removing the diagonal is bounded by $k^2$ times the individual root error. The diagonal is retained exactly on both sides of the comparison. The four shifted families can be treated together by taking $k=4(r-2)$ and indexing by $4i+2(d-1)+b$. The signed components are read directly from the original tree after the selected shear. Group the diagonal by the four shears. For each shear sum the component squares over its source lane before changing variables. This uses just four changes of variables for each sign. Every interior difference occurs twice on the original cube.

**Combining the squares.** Let $U$ be the sum of all the original differences, $A$ the sum of the interior differences, and $B$ the sum of the four boundary differences. Thus $U=A+B$ exactly. Put $R=\sum_S S h_S$, with $S$ ranging over shears. Orthogonality, applied to all terms, to individual lanes and to the shifted terms respectively, gives
$$
 \|U\|^2=I+J,\qquad \sum_S\|h_S\|^2=2I,\qquad \|R\|^2=2I .
$$
Write $D_s=\sum_S\|g-Sg\|^2$ and $D_f=\sum_F\|g-Fg\|^2$ for the shear and flip contributions.

For each shear expand the nonnegative square $\|4(g-Sg)+S h_S\|^2$. Change variables in the product $(Sg)(S h_S)$ and in $(S h_S)^2$. This gives
$$
 8\langle g,h_S\rangle-\|h_S\|^2
 \le 8\langle g,S h_S\rangle+16\|g-Sg\|^2.
$$
Since $\sum_S h_S=2A$ and $8\langle g,R\rangle\le4\|g\|^2+4\|R\|^2$, summing yields
$$
 16\langle g,A\rangle\le 4\|g\|^2+10I+16D_s .
$$
For a boundary difference $Z$ and its flip $F$, changing variables gives $\langle Fg,Z\rangle=-\langle g,Z\rangle$. Expand $2\|g-Fg-2Z\|^2\ge0$ and sum to get
$$
 16\langle g,B\rangle\le 8J+2D_f .
$$
Add the two inequalities and use $8J\le10J$. The only remaining inner product is with the full sum $U$,
$$
 16\langle g,U\rangle\le4\|g\|^2+10\|U\|^2+16D_s+2D_f.
$$
Pointwise, for $\rho=U-g$,
$$
 16gU-4g^2-10U^2=2g^2-4g\rho-10\rho^2.
$$
The last two terms cost at most $\delta(4+10\delta)$ when $|\rho|\le\delta$ and $|g|\le1$. Telescoping supplies $\delta\le4rH^6\eta$. With the comparison errors of §7.1 this proves the slightly stronger estimate $V(f)\le8D_s+D_f+H^{30}\eta$, hence (12). There is no need to evaluate the four individual correlations $\langle g,Z\rangle$.

**Formal scope.** In `spectral_gap`, an input tree has numerator bound $b$, step error $e$, and $n=2r$. The centered leaf and every difference are doubled to avoid division. The conclusion compares twice the square of this doubled centered leaf with 16 times the sum of squares of the doubled shear differences and twice the corresponding sum for the flips, all in squared numerator units. A second family of counting trees has scale $WD$. Its explicit error is the sum of the comparison costs and $WD\,\delta'(4nb+10\delta')$ with $\delta'=2ne$. To read the bound in ordinary units divide by $8WD$ and by the square of the input denominator, and include the propagation costs for the chosen endpoint trees. Lean works throughout with the cleared inequalities. The threshold and the index are packed into extra high parameter bits, independently of $n$. In particular the vertex space itself need not accommodate the threshold. In `spectral_counting`, for any short precision $a>0$ and short grid bound $b_0$, the parameters are chosen before the test $f\le b_0$. With input denominator $M$, take $b=Mb_0$. The error before endpoint propagation is at most $560n^4b^2WD/a$ in numerator units. This bound follows from the integer inequalities, even if $n$ is nonstandard.

### 7.3. Short walks

Take a lazy step $K$ with eight identity choices and one of each move, all sixteen choices equally likely. Write $x=f(z)$, $p_i=f(S_i z)$ for the eight neighbors, $y=Kf(z)$, and $c=M(f)$. Then $16y=8x+\sum_i p_i$. Expanding and using $(\sum_i p_i)^2\le8\sum_i p_i^2$ gives
$$
 256(y-c)^2+8\sum_i(x-p_i)^2
 \le 16\left(8(x-c)^2+\sum_i(p_i-c)^2\right).
$$
The eight-term inequality follows by three rounds of $(u+v)^2\le2(u^2+v^2)$. Average the display and apply the one-move comparison to the centered squares. Recenter the new square at $c'=M(Kf)$ using
$$
 (y-c')^2-(y-c)^2 = 2(c-c')(y-c')-(c-c')^2.
$$
The linear term is controlled by the tree defining $c'$ itself. Dropping the last, nonpositive term and applying (12) gives
$$
 V(Kf)\le V(f)-\tfrac1{32}\sum_{S\in\mathcal S}\|g-Sg\|^2+O(H^{15}\eta)
          \le (255/256)V(f)+H^{32}\eta . \tag{13}
$$

Let $j_*$ be the least power of two at least $(4P+10)L$. Set $Q=2^{j_*}$ and $s=256j_*$. Rounding up costs a factor of at most two and makes the walk word width $4s$ a power of two, as needed in §8. For an indicator $f$, use the same set of $b=16^s$ words at every time $i\le s$. Read the four-bit symbols starting at the low end. Symbols 0 through 3 select individual flips, 4 through 7 select the shears, and the rest leave the vertex fixed. Write $R_{z,i}(y)$ for the result of the first $i$ moves of word $z$ starting from $y$. We have a bounded formula for this value by §8.1. Set
$$
       P_i(y)=\sum_{z<b} f(R_{z,i}(y)),\qquad f_i(y)=P_i(y)/b .
$$
**Exact recurrence.** Let $S_a$ be the move for symbol $a$. For $i<s$,
$$
 R_{(a+16z)\bmod b,i+1}(y)=R_{z,i}(S_a y).
$$
Reduction modulo $b$ changes none of the first $s$ slots. The remaining equality follows by induction on $i$ since removing the low slot shifts all later slots down by one. Compute the short sum on $[16b)$ in two ways. Reducing the index modulo $b$ repeats the original sum sixteen times. Writing the index as $a+16z$ and using the equality gives
$$
             16P_{i+1}(y)=\sum_{a<16}P_i(S_a y).
$$
Thus $f_{i+1}=Kf_i$ exactly, even with the unused high symbols. Each $R_{z,i}$ is a permutation by bounded induction on $i$. To find the unique preimage at the next time, first undo the last move, which is an involution, and then use the induction hypothesis.

**Iteration in blocks.** Choose the trees for all times together, including the two nonnegative components of every centered square. Subtract the negative component's root value from the positive component's root value and truncate below at zero. Denote the resulting variance numerator by $v_i$. The contraction has the form
$$
 512v_{i+1}\le510v_i+E.
$$
Truncating preserves this inequality because $E\ge0$. Bounded induction on $t\le256$ gives
$$
 (512+2t)v_{i+t}\le512v_i+2tE.
$$
Indeed, $(512+2(t+1))510\le512(512+2t)$ and $512+2(t+1)\le1024$ in the induction step. Thus $2v_{i+256}\le v_i+E$. Induct on the block count, with binary powers bounded by $Q$, to obtain
$$
 Q v_s\le v_0+Q E.
$$
This avoids forming $255^s$ or iterating a construction of new formulas.

**Quantitative form.** The Lean theorem `walk_counting` takes a uniformly defined integer sequence on a grid of size $b>0$. It proves the estimate for every sequence satisfying the exact lazy recurrence. The mean trees use scale $ed$, the square trees $WD$, and $B=edb$. The time index and all thresholds are allowed to use high parameter bits. For any short $Q=2^{j_*}$ choose $e,W\ge 49680n^4Q$. The proof gives $v_0\le8B^2WD$ and $QE\le B^2WD$. Since both components of the centered difference were doubled, the variance estimate is $v_i/(4B^2WD)$. The theorem also controls the drift in the mean by comparing the original tree roots for successive times. After normalization this gives
$$
 V(f_s)\le \frac{9}{4Q},\qquad
 |M(f_i)-M(f_0)|\le \frac{i\,n(n+3)}{e}.
$$
With $Q\ge H^{4P+10}$ both bounds have room for the error in (14). At a different choice of tree precision the comparison pays the sum of the two one-step errors per level. One can choose the precisions still higher in the paper, as in §7.1. The theorem `WordPaths.count_step` verifies the recurrence above for the paths constructed in §8.1.

If two sets $U,V$ undergo pairwise independent uniform $s$-step walks $W,W'$, it follows that
$$
 \mathrm{av}\ \mu(WU\cap W'V)
                    \le \mu(U)\mu(V)+H^{-4P}. \tag{14}
$$
Here and below $\mathrm{av}$ is an exact short average. For convenience define the permutation used on sets by $W_z=R_{z,s}^{-1}$. Then $y\in W_z U$ holds exactly when $R_{z,s}(y)\in U$. This convention has the uniform walk law because the moves are involutions and reversing the symbols permutes the words. The proof of (14) can use the membership test directly. Independence gives the product of the two walk averages. Pass this short average through $M$ by rule 1. Center both factors and bound the cross term by half the sum of the two variances using $2uv\le u^2+v^2$.

## 8. Projections that discard one block

Write $u=\lceil L/2\rceil$ and $q=4^u$, so $H\le q\le 4H$. From a pair of words of length $r+u$ delete the bottom $u$ bits of each, meaning indices $0,\ldots,u-1$. Denote this pair of deleted blocks by $c$, a $2u$-bit word. Renumber the remaining bits starting at zero. Apply a walk $W_c$ of §7 to the remaining pair of length $r$. This defines a map to a cube with $q$ times fewer points.

A single label specifies all $q$ walks. Let $b=2^{4s}=Q^{1024}$. A walk word consists of $s$ groups of four bits. Identify it with a field element of $\mathbb F_b$ by §1.3. Here $b=H^{O_P(1)}$ and $q<b$. For $c<q$ let $t_c$ be the field element with **binary code** $c+1$. These elements are distinct and nonzero. Use two independent uniform field elements $(a,d)$ as the label, taking $8s=O_P(L)$ bits. Put
$$
                         w_c=t_c(a+t_c d).
$$
This is the curve of §5 through zero. For distinct $c,c'$ the determinant $t_ct_{c'}(t_c+t_{c'})$ is nonzero. Thus the map from labels to $(w_c,w_{c'})$ is a permutation of the $b^2$ ordered pairs. The proof in §5 already gives the inverse.

**What the intersection theorem checks.** In `walk_mixing`, assume a cube of two $r$-bit words with $r\ge 2$, the stated power-of-two condition on $j_*$ and a short $Q=2^{j_*}$. The field, the walk and all scales are chosen before the block indices and the two bounded predicates. The theorem constructs the path counts, proves their recurrence and proves that the walk graphs are permutations. For any distinct pair of indices it supplies the intersection estimates.

Write $R_1,R_2$ for the two initial tree roots with denominator $B=edb$ and $G_z$ for the intersection root at label $z$ with denominator $\sigma$. The theorem chooses the precisions before the tests and supplies trees satisfying
$$
 \frac{1}{b^2}\sum_{z<b^2}\frac{G_z}{\sigma}
     \le \frac{R_1R_2}{B^2}+\frac{12+2s}{Q}.
$$
This is a cleared integer inequality in Lean. Its last term fits inside the error in (14), with room to compare trees. There is no path-count hypothesis in this version of the theorem.

### 8.1. Evaluating a long composition

The projection will be repeated $O(H/L)$ times. Its labels fit in $O(H)$ bits, but storing all successive vertices could take order $H^2/L$ bits. The following computation avoids that cost. It also supplies the walk evaluation used in §7.3.

Represent an $r$-bit word $x$ by $\sum_{i<r}x_i Z^{r-1-i}$ over $\mathbb F_2$. Thus $T$ multiplies by $Z$ modulo $Z^r$. The four boundary flips add $1$ or $Z$ to one polynomial. Deleting the bottom $u$ bits reduces both polynomials modulo $Z^{r-u}$. Every subsequent operation respects this reduction. Hence for a prescribed sequence of moves we can perform **all** operations on ordinary binary polynomials without truncation and read the appropriate low coefficients at any requested time. For $O(H)$ moves the degree is bounded by the initial word length plus twice the total number of moves, say $N=O(H)$.

**Separate the coefficients into columns.** Choose $N$ large enough to bound both time and degree. Take $p=2^w>N$, with $w=O(\log H)$ a power of two, and use §1.3. Set $h=\lfloor N/w\rfloor$ and $K_0=2^{w(h+1)}$. For a binary polynomial $A$ with coefficients $a_i$, padded with zeros, write
$$
 A(Z)=\sum_{i<w}Z^i A_i(Z^w),\qquad
 A_i(X)=\sum_{j=0}^h a_{i+wj}X^j. \tag{15}
$$
Each $A_i$ has a legal code in the convention of §5. In descending order, place its binary coefficients in $h+1$ slots of $w$ bits each. The code is below $K_0$, since $w(h+1)\le N+w$. We only need a code for one requested column at a time.

For fixed $t\in\mathbb F_p$, carry the vector $(A_i(t))_{i<w}$ for each of the two polynomials. Addition acts componentwise. Multiplication by $Z$ moves entry $i$ to $i+1$ for $i+1<w$ and places $t A_{w-1}(t)$ at entry zero. Indeed the wrapping column acquires a factor of $X$. The leading coefficient in that column is zero before the shift by the degree bound. Apply this rule twice for $T^2$. A flip adds the vector for $1$ or its single shift. These operations give a deterministic update on a state of $k=2w^2$ bits. They make sense even on vectors that do not come from binary polynomials.

Here are the bounds used by `column_setup`. Take $Y=2\cdot 2^N+C$ with a sufficiently large standard constant $C$. The field construction gives $N<\lfloor\log_2Y\rfloor\le p$ and $w\le 2\lceil\log_2\lfloor\log_2Y\rfloor\rceil$. Thus $2k^2\le\lfloor\log_2Y\rfloor$. With $r_0=\lfloor\lfloor\log_2 Y\rfloor/k\rfloor$, the power $2^{kr_0}$ is available and $r_0^2\ge N$. The two levels of §1.1 suffice for the entire computation at $t$.

At the requested time existentially quantify two binary strings below $K_0$. Require the current degree bound and, for every $t<p$, agreement of their columns with the short computation. Existence follows by bounded induction. The original strings work at time zero. One step uses binary shifts and XOR on the witnesses at the preceding time, and the update rules prove agreement. For uniqueness, each column polynomial has degree at most $h<p$ and agrees at all $p$ points. The polynomial agreement lemma of §5 applies to its code. Hence each column is unique, and division of the degree by $w$ identifies every bit of the original strings. This proves the bounded definition, with no list of long intermediate states. Lean's `ColumnRoom.simulate` proves this induction for any bounded invariant and compatible update.

For example, after shortening a word of length $r$ to $r-u$, the deleted bits are coefficients of degrees $r-u$ through $r-1$. The surviving coefficients retain their degrees. In particular a flip at the new highest index still adds $1$.

**From prescribed moves to projections.** In the interleaving of §7.2, degree $j$ of $x$ occupies bit $2j$, and degree $j$ of $y$ occupies bit $2j+1$. Thus reducing a vertex to its low $2r$ bits commutes with any prescribed sequence on a larger cube, provided $r\ge 2$. The four flips affect only the low four positions. A shear reads coefficients of smaller degree. Lean's `read_move` proves the correspondence at one step, and `prescribed_walks` gives one bounded function for every word, start and time.

For a composition, keep all prescribed moves on the largest cube. Supply a tentative **word of moves** in blocks of $s$ symbols each. Its total width is $4s$ times the number of projections, hence $O_{C,P}(H)$ bits. At each block boundary read the current vertex by reducing the large-cube result modulo the current cube size. If the next size is $M$, divide the current vertex by $M$ to obtain the deleted block $c$. Require the next $s$ symbols to be the reversal of $w_c$ for the supplied label. Reversal implements $W_z=R_{z,s}^{-1}$. The test is bounded, including the query for any symbol in any block.

The empty word works for the identity. A valid prefix extends by appending the required block, since later symbols cannot affect earlier states. Conversely a valid longer word restricts to a valid prefix. The agreement under reduction proves that the new visible endpoint is exactly the required one-block projection. Bounded induction on the number of blocks gives existence and uniqueness. No record of intermediate vertices is needed. The Lean theorems `shrinking_projections` and `Projector.append_label` verify these assertions. A word of $sJ$ symbols fits below $D_{\rm word}=2^{4sJ}$, and a sequence of $J$ labels fits below $D_{\rm word}^2$. The same field of size $b$ is used at every depth. In the formalization depth counts projections already applied. Thus depth $i$ corresponds to $\Omega_{J-i}$ below.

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

Indeed, $\Pi_\lambda B=\bigcup_c W_c B_c$. Write $\delta=H^{-4P}$. We need only a lower bound on the **average** size of each moved section. For a fixed $c$ use any different index, possible since $q\ge2$. Apply (14) to the complement of $B_c$ and the full cube at that other index. Complementing the resulting estimate gives
$$
                 \mathrm{av}_\lambda\mu(W_c B_c)
                    \ge \mu_c-\delta-O(H^{-5P-3}).
$$
Here the extra error just compares the trees for a set, its complement and the full cube. Since each moved section is contained in the image, $\mu_c\le t+2\delta$. This avoids an induction on invariance for individual walk words.

For any fixed label the union density is at least the sum of the individual densities minus the sum of the densities of pairwise intersections, up to the tree errors. This follows pointwise by two-term inclusion-exclusion on the short list. Average over labels. Bound each mean intersection by $\mu_c\mu_{c'}+\delta$ using (14). The section comparison gives $q\mu(B)$ from the sum of the section densities. Thus
$$
 q\mu(B)\le t+q\delta+q^2\big((t+2\delta)^2+\delta\big)+H^{-5P}.
$$
The elementary tree errors, including the $q$ complement comparisons, fit within the last term by §7.1 since $q\le4H$ and $\eta=H^{-10P-100}$. As $t\le2H^{-P}$, the excess is $O(H^{2-2P})$, which gives (16) for sufficiently large $H$. All averages here except the vertex means are exact short sums. There is no average over the labels of an entire composition.

**Cleared inequality.** The proof in Lean works directly with the $q$ sections on the high $2u$ bits. Their roots are the values at level $2r$ of the large tree, with the remaining bits fixed. The top $2u$ levels of that same tree form an approximate averaging tree on $q$ entries. Comparing with the exact short sum gives the section estimate without permuting coordinates.

For the numerical statement, let $B$ be the common denominator, $\omega$ the inverse precision, $v$ the numerator for the large set, and $a$ an upper bound for each image numerator. Assume $(2r+2u)Q\le\omega$. A common supply of trees for the $(b^2)q^2$ indexed events is enough. The two input roots and the intersection roots in (14) may initially have different scales. Comparing the trees after cross multiplication costs at most $10/Q$ in the product estimate. Write
$$
 C=22+2s,\qquad
 \mathcal R(q,C)=qC+(q+1+q^2)+q^2(3C+6)+q.
$$
The statement `one_block_density` gives
$$
 QB\,qv\le QB\,a+Qq^2a^2+\mathcal R(q,C)B^2 .
$$
Here the $qC$ term pays for the marginal estimates, the next group pays for the union comparison, and $q^2(3C+6)$ bounds the ordered pairs including the empty diagonal. The last $q$ comes from the high levels of the original tree. Using ordered pairs only weakens inclusion-exclusion.

Choose $Z>0$ and integer $E_0$ with $B=ZE_0$. If
$$
      8Zq^2\le D^2,\qquad 2Z \mathcal R(q,C)\le Q,\qquad Da\le2B,
$$
then $qv\le a+E_0$. Indeed, each of the last two terms in the preceding bound costs at most $QBE_0/2$. This is `density_inequality`. The denominator can be multiplied by $Z$ without changing precision. With $Z=H^{2P-4}$ the first two conditions hold for sufficiently large $H$ by the bounds above. The instantiated theorem `DensityData.density_step` applies to a projected predicate at any depth, provided the scale, power and tree-supply hypotheses are met. The estimates for the next depth may be chosen separately for every extended label string.

## 9. One induction on target intervals

We now give the integer proof used in Lean. The asymptotic choices above illustrate the estimates. Here we choose all scales simultaneously, using the cleared form of §8.2. Fix a $\Delta_0(\mathsf R)$-definable injection $f$ from $[m]$ to $[b]$ with a term bound on its values. A precision parameter $\rho$ is **short** if $\rho\le(\log_2 X)^a$ for some model element $X$ and some fixed standard natural number $a$, with logarithms rounded down. We prove
$$
                          \rho m\le(\rho+1)b.
$$
There is no size condition relating $X$ to $m$ or $b$. We may suppose $b<m$, hence $m>0$.

### 9.1. Choosing the sizes

Choose a short $q=2^{2u}$ with $u$ a power of two and $q\ge\max(65536,\lfloor\log_2 m\rfloor+1,\rho+1)$. To see this, enlarge $X$ to $Y$ dominating $2m$ and the fixed cutoff for the field construction at exponent $a+16$. Choose a field of order $2^u$ between $\lfloor\log_2 Y\rfloor^{a+16}$ and $\lfloor\log_2 Y\rfloor^{4(a+16)}$ as in §1.3, then square its size. This also handles the case $a=0$.

Put
$$
 J=\left\lfloor\frac{\lfloor\log_2 m\rfloor}{2u}\right\rfloor+1,\quad
 R=2^{2uJ},\quad D=q^{12},\quad N=DR,\quad Z=q^{20}.
$$
Then $J\le q$ and $m\le R\le mq$. To obtain $R$, take the power with exponent $2u(J-1)$ in the initial segment of the binary powers through $m$, then multiply by $q$. We write $q^j$ for the corresponding binary shifts, for $0\le j\le J$. Use the cube $\Omega_j$ of size $N_j=Dq^j$, with two words of length $12u+uj$. Embed $[m]$ as the initial interval of $\Omega_J$ in numeric order.

Take $j_*=64(2u)$, $Q=q^{64}$ and $s=256j_*$. Thus $j_*$ is a power of two and the field in §8 has size $2^{4s}>q$. A full sequence of moves fits below $2^{4sJ}=R^{65536}$, and the labels fit below its square. These bounds are fixed powers of available elements. With $C=22+2s$ we have $C\le q^2$, since $2u\le q$ and $32790\le q$. The polynomial $\mathcal R(q,C)$ of §8.2 is at most $q^8$. In particular
$$
  8Zq^2\le D^2,\qquad 2Z \mathcal R(q,C)\le Q,\qquad
  D(2J+1)\le Z,\qquad (1+q)Z\le Q .
$$
The theorems `pigeon_radix`, `pigeon_round` and `pigeon_instance` check these choices.

### 9.2. The induction

For an interval $I=[a,a+w)\subseteq[b]$ put $A_I=\{x<m:f(x)\in I\}$. A projection $\pi:\Omega_J\to\Omega_j$ is specified by $J-j$ labels as in §8.1. Use one family of trees with parameters coding the depth, the labels, $a$ and $w$. Take the inverse precision to be at least $(\log_2 N)Q$ and multiply denominators by $Z$ so the common denominator is $B=ZE_0$. Write $v(\pi,I)$ for the root numerator for $\pi A_I$. The claim for every $w\le q^j$ is
$$
 N_j v(\pi,I)\le Bw+N_j(2j+1)E_0
                 \quad\text{for all such }I,\pi . \tag{17}
$$
This is a bounded induction on $j$. In Lean the depth index is $J-j$. All parameters in the claim have explicit bounds. Membership in the image requires just a bounded existential over $x<m$. More explicitly, for a parameter $t$ encoding depth, labels and interval, the test at a candidate image point $y$ is
$$
          \exists x<m\ \bigl(a\le f(x)<a+w\ \land\ \pi(x)=y\bigr).
$$
The graph of $f$ may query $\mathsf R$. The projection graph uses the computation of §8.1. Assign false to invalid parameters. Apply the family construction of §6.4 to this one predicate, enlarging the ambient witness to fit the codes and precision. This fixes the root function before the induction starts. The same tree entry is used whenever an extended label string and interval are reused.

**Why every projection?** Fix a parent projection and one child interval. To bound that child's contribution in the parent cube, the one-block inequality of §8.2 needs an upper bound after **each** possible next label. These are precisely the projections covered by the induction hypothesis one level down. The inequality then divides the bound, including its accumulated error, by $q$. Adding the $q$ children thus preserves the old error. Only the new errors from projection and union have to be added at this level.

For $j=0$ the interval is empty or a unit interval. Injectivity makes the image empty or a singleton, so the point estimate gives (17).

For the step split an interval of width $w\le q^{j+1}$ at relative positions $\min(w,cq^j)$, $0\le c\le q$. The $q$ widths $w_c$ sum to $w$, including any zeros. Fix $\pi$ down to $\Omega_{j+1}$. Every one-block projection of $\pi A_{I_c}$ has numerator at most
$$
                 a_c=\left\lfloor Bw_c/N_j\right\rfloor+(2j+1)E_0
$$
by (17) for the extended labels. The floor avoids a divisibility assumption on $B$. We have $Da_c\le 2B$ by $Dw_c\le N_j$ and $D(2J+1)\le Z$. Thus §8.2 gives $qv(\pi,I_c)\le a_c+E_0$. The parent image is the union of the child images. The short union comparison costs at most $E_0$ by $(1+q)Z\le Q$ and the precision choice. Therefore
$$
 \begin{aligned}
 v(\pi,I)&\le \sum_c v(\pi,I_c)+E_0\\
          &\le \frac1q\sum_c(a_c+E_0)+E_0\\
          &\le \frac{Bw}{N_{j+1}}+(2j+3)E_0 .
 \end{aligned}
$$
No disjointness of the projected images is required. The induction is `IntervalFrame.interval_induction`.

### 9.3. The root

At $j=J$, take the identity projection and $I=[b]$. The image is $[m]$. Comparing its root with the initial segment estimate costs at most one further unit $E_0$. Cancel this positive unit in (17) to obtain
$$
          Zm\le Zb+N(2J+2)\le Zb+q^{15}m .
$$
The last step uses $N\le q^{13}m$ and $2J+2\le q^2$. Division by $q^{15}$ gives $q^5m\le q^5b+m$. Since $\rho+1\le q^5$ and $b<m$, this implies $\rho m\le(\rho+1)b$.

This proves the model bound for every short $\rho$. The bounded choice in the proof map applies it to the free predicate. In particular $\rho=\lfloor\log_2 X\rfloor^a$ gives (A), and hence (D). First-order completeness applies separately for each fixed $a$. The bound does not in general exclude a surplus of one.

### 9.4. Returning to arithmetic

Fix an arithmetic model of $I\Delta_0$ and interpret $\mathsf R(x,y)$ by a bounded formula $\varphi(x,y;\gamma)$ with parameter values in that model. Every bounded formula of the expansion has a bounded arithmetic definition under this interpretation. Indeed, the terms are unchanged, a query becomes an instance of $\varphi$ after renaming bound variables, and the Boolean operations and bounded quantifiers preserve the claim. In particular each expanded induction instance holds by arithmetic induction on the translated formula. This proves the specialization asserted at the beginning, by completeness and universal closure over $\gamma$. Taking the empty interpretation also gives conservativity on arithmetic sentences.

The arithmetic schema in Lean allows $X=0,1$, taking $\log_2 0=0$ by convention. For positive $a$ the left side of the inequality then vanishes. For $a=0$ use the instance at $X=2$, since the empty product is one. More generally, if $r\le H^a$ and $b<m$, then $r(m-b)\le H^a(m-b)\le b$. The case $m\le b$ is immediate. This gives the original model theorem for any short coefficient.

Apply the arithmetic bound to §1.2 with $H^a=9$, obtained by taking $X=2^9$ and $a=1$ independently of the gap endpoint $x$. Writing $h=\lfloor\log_2 x\rfloor$, the putative injection would give $81xh\le80xh$ with $xh>0$. This proves the interval assertion. For arbitrary $x$, apply it at $x+6$ to obtain a prime above $x$.

### 9.5. Four squares

Berarducci and Intrigila [10] proved the four-square theorem over bounded induction with a weak pigeonhole principle. We give the reduction used here to make the required instance of (A) explicit. Work in an arbitrary arithmetic model and let $S(n)$ say that $n$ is a sum of four squares with each coordinate at most $n$. This bound is automatic since $u\le u^2$.

**The modular step.** For an odd prime $p$, suppose $x^2+y^2+1\equiv0\pmod p$ has no solution. Then $-1$ is a nonsquare, and $t=x^2+1$ is nonzero and never the negative of a square. Use representatives in $[p]$. Set $h(x)=0$ for $2x<p$ and $h(x)=1$ otherwise. Within either half, $x^2$ determines $x$, since roots of the same square are equal or opposite.

Route six rows of length $p$ into five rows of length $p$, indexed from zero. All column calculations are modulo $p$. In the first four rows preserve the row and send $x$ to $x^2$ in the lower half and to $-x^2$ in the upper half. A collision across halves would make $-1$ a square, since the upper root is nonzero.

For input row $4+i$, $i=0,1$, use the following rule.

* If $t$ is a square, let $y^2=t$ with $h(y)=i$. Both halves have a root since $t\ne0$. Use row $4$ and column $z=x+y$. Now $z^2=2xz+1$, so $z\ne0$ and $2z$ is invertible. Thus $z$ determines $x$, then $y$ and $i$.
* Otherwise use row $2i+h(x)$ and column $t$. The first four rows cannot use this column. The output row determines $i$ and $h(x)$, and $t$ determines $x^2$, hence $x$.

This bounded relation is total and collision-free. Taking $X=2^6$ and $a=1$ gives $36p\le35p$, a contradiction.

**Descent.** Replace the solution coordinates by their distances $r,s$ to the nearest multiples of $p$. Then $0<r^2+s^2+1=mp<p^2$. Choose the least $m>0$ with $S(mp)$, using this witness as an upper bound. Write $N(A)=mp$ for the sum of squares of $A=(a,b,c,d)$. Suppose $1<m<p$. Round $A/m$ coordinatewise to the nearest integers $X=(x,y,z,w)$, breaking ties down. The sum $E$ of the four squared distances between $A$ and $mX$ is at most $m^2$. Equality requires all distances to be $m/2$. In that case each coordinate is $mk+m/2$ and the four copies of $(m/2)^2$ add to $m^2$, giving $m^2\mid mp$. The same divisibility holds if $E=0$. Both contradict $1<m<p$.

Put $D=A\cdot X$. Let $n$ be the sum of squares of
$$
 |D-p|,\quad |ay+cw-bx-dz|,\quad |az+dy-cx-bw|,\quad |aw+bz-dx-cy|.
$$
Expanding gives
$$
 n+2pD=mpN(X)+p^2,\qquad E+2mD=mp+m^2N(X).
$$
Hence $mn=pE$. Since $p$ is prime and $m<p$, we have $n=kp$ and $mk=E$. This gives $S(kp)$ with $0<k<m$, a contradiction. All absolute differences are expressible by adding the two truncated differences.

Thus $S(p)$ holds for every odd prime, and $S(2)$ is immediate. Setting the shift in the first coordinate to zero gives Euler's identity $N(A)N(X)$ for the sum of the four squares, so representations multiply. A least counterexample to $S$ would exceed one. It has a prime divisor and a smaller quotient, both represented. This last bounded minimization avoids any list of prime factors.

## 10. Formal statements and verification

The [formalization for this revision](https://github.com/coharuhi/idelta0-primes/tree/6a67dca037b745e2e05bfb850e399b3c20f46f32/lean) uses Lean 4 [23], Mathlib [24] and the Foundation library of Saitou and Noguchi [25]. Foundation supplies the first-order syntax, proof system, soundness and completeness, and the arithmetic infrastructure, including the bounded graph of exponentiation.

The separate [LK certificates](https://github.com/coharuhi/idelta0-primes/tree/1d9876320a2b68b9102a01c574903340647c263f/lk) cover (D) and the two prime statements. Their full replay uses shared proofs with bounded definitions and substitution. A fully expanded primitive LK proof has not been produced. Some intermediate constructions differ across presentations. The first design in §3 adapts the weighted choice in the LK argument to selecting one symbol at a time. The bound $48K^2L$ is for this presentation. The formal proofs retain their own parameters.

Foundation presents bounded induction both as $I\Sigma_0$ and as $I\Delta_0$. The formal equivalence used here is `IDeltaZero_equiv_ISigmaZero`. The module `Relativized/Language.lean` adds one binary symbol, the equality axioms for the expansion, the lifted arithmetic theory and bounded induction with parameters in the expanded language. `Relativized/Models.lean` proves the equivalence between first-order provability and truth in all the expansions used above. `Relativized/Targets.lean` defines (D) and (A) directly with the new atom.

The shared argument is in the namespace `Relativized.Proof`. The interval proof takes a function with a bounded graph. Bounded minimization reduces the relational assertion to this form. After the two first-order conclusions in the expansion, `Interpretation.lean` and `Specialization.lean` implement §9.4. The arithmetic applications require only the specialized interface. All module names below are relative to `BoundedPrimes`, with the first two in its `Relativized` directory and the last in `FourSquares`.

| Statement | Lean declaration | File |
| --- | --- | --- |
| Doubling for the free predicate (D) | `doubling_provable` | `Main.lean` |
| Quantitative form (A), for each fixed exponent | `quantitative_provable` | `Main.lean` |
| Arithmetic schema with parameters | `pigeon_idelta0` | `PigeonSchema.lean` |
| Doubling for bounded arithmetic relations | `double_pigeonhole_idelta0` | `PigeonSchema.lean` |
| Model inequality for short coefficients | `weak_pigeonhole` | `WeakPigeonhole.lean` |
| A prime above every element | `unbounded_primes_idelta0` | `UnboundedPrimes.lean` |
| Prime in $(x,x^{11}]$ for $x\ge6$ | `prime_bound_idelta0` | `PrimeStatements.lean` |
| Representation by four squares | `four_squares_idelta0` | `Main.lean` |

For example, the expanded arithmetic conclusion about primes is
$$
 I\Delta_0\vdash\forall x\,\exists p\,\bigl(
 x<p\ \land\ 1<p\ \land\
 \forall d<p+1\,((\exists t<p+1\,\,p=dt)\to(d=1\lor d=p))\bigr).
$$
The theory includes no assumption of total exponentiation or additional counting or pigeonhole principle. The expression $I\Delta_0(\mathsf R)\vdash$ refers to the first-order proof relation. The Lean proof uses completeness. Extracting a concrete first-order derivation tree is a separate task.

**Verification record.** With Lean 4.36.0 and Foundation at [commit 14119ba5](https://github.com/FormalizedFormalLogic/Foundation/tree/14119ba5988abb0b18853362c94f7cde76673b50), the audit accepted 1,556 named declarations and Lean replayed their exported proofs. Bailey's independent checker Nanoda [26] checked the ten principal conclusions and their dependencies, 16,242 declarations. Both checks allow propositional extensionality, classical choice and quotient soundness in the Lean metatheory. The project also checks that the prime and four-square conclusions depend on the quantitative theorem through arithmetic specialization. The correspondence of the formal definitions with the intended mathematics and the details of this exposition remain open to review.

**Provenance.** OpenAI GPT-6.3 Astra generated the mathematical argument, the exposition and the Lean development under human direction. The project also received feedback from Anthropic's Claude. The verification record describes machine checks of the formal development. The exposition and the application of the translation in §11 require separate mathematical review.

## 11. Propositional consequences and proof depth

This section invokes the Paris–Wilkie translation externally. The Lean formalization ends with the first-order results of §10. In particular it contains no Frege proof generator.

### 11.1. The doubling family

By the Paris–Wilkie translation [27] as stated by Pudlák [11, Theorem 10.2.2], a proof in $I\Delta_0(\mathsf R)$ of the universal closure of a bounded formula gives Frege proofs of its propositional translations. For a fixed arithmetic proof their depth is bounded by a constant and their size by a polynomial in the numerical inputs. Bounded quantifiers expand to finite conjunctions or disjunctions. The atom $\mathsf R(i,j)$ becomes the variable $p_{ij}$.

Apply this to (D) at $b=n>0$. Simplifying the numerical comparisons gives
$$
 \left(\bigwedge_{i<2n}\ \bigvee_{j<n} p_{ij}\right)
 \quad\longrightarrow\quad
 \bigvee_{\substack{i,i'<2n\\i\ne i'}}\ \bigvee_{j<n}
          (p_{ij}\land p_{i'j}). \tag{18}
$$
This is the weak pigeonhole tautology, with no row uniqueness clauses. Equivalently one can keep pairs with $i<i'$ by contracting duplicates. The formula being translated contains the free predicate itself. An arithmetic schema proved separately for every bounded definition of a relation would not by itself supply this translation.

**Earlier bounds.** The argument of Paris, Wilkie and Woods [1] gave quasipolynomial size at bounded depth. For the development of this bound see Krajíček [28] and the alternative proof of Maciel, Pitassi and Woods [29]. Atserias [2] obtained a size bound of $n^{O(d(\log n)^{2/d})}$ at depth $O(d)$. Alekseev et al. [12, end of §7] distinguish the question of polynomial size for (18) in constant-depth Frege from their lower bound for $\mathrm{Res}(\log)$. The upper bound here applies to constant-depth Frege.

### 11.2. Smaller surpluses

For a fixed positive integer $c$ and $n\ge2$ set
$$
 m=n+\left\lceil\frac{n}{(\log_2 n)^c}\right\rceil,\quad b=n,\quad X=2n,\quad a=c.
$$
Since $\lfloor\log_2(2n)\rfloor>\log_2 n$, we have $H^a(m-n)>n$. The factor two in $X$ ensures strictness even when the surplus needs no rounding. Use the actual numerical value of $H$ for the log graph in (A). All closed arithmetic parts are fixed bounded formulas on inputs polynomial in $n$. Their expansions can be evaluated from the leaves upwards by constant-depth polynomial-size derivations. The inequality is false, leaving (18) with $m$ in place of $2n$. For a floor instead of a ceiling, $X=n^2$ supplies slack for all sufficiently large $n$, since $H/\log_2 n$ tends to two and $n/(\log_2 n)^c$ tends to infinity.

**Dependence on the exponent.** For each fixed $c$ the conclusion supplies some depth $h_c$ and a polynomial size bound depending on $c$. Buresh-Oppenheim, Beame, Pitassi, Raz and Sabharwal [13, Corollary 5.18] fix the depth $h$ and the exponent $s$ first, then obtain a surplus exponent $c$ excluding that depth even at size $2^{(\log_2 n)^s}$. Taking $s=2$ shows why a single depth for every $c$ would be untenable. In our argument changing the precision changes the bounds on table lengths and summations. The number of nested block constructions in §1.1 is fixed only after a length exponent has been chosen. We give no quantitative bound on the depth resulting from elimination of cuts.

One can see a related obstruction directly for general short-sum formulas. Set $Y=2^H$ and ask for the parity of the sum of $N=H^k$ independent bits $\mathsf R(i,0)$. For fixed $k$, take a bounded graph of the exact sum using only numerical parameters independent of the oracle and bounded by fixed powers of $Y$. Test whether the resulting sum is odd. Expansion and restriction of the other oracle atoms give an unbounded-fan-in AND/OR circuit with input negations and size $Y^{O_k(1)}=2^{O_k(N^{1/k})}$. At a fixed depth $d\ge2$, Håstad's parity lower bound [14] requires size $2^{\Omega_d(N^{1/(d-1)})}$. Thus the depths of these parity tests cannot be bounded independently of $k$. This observation concerns the summation construction. It gives no lower bound for proofs of the doubling family itself.

## References

[1] J. B. Paris, A. J. Wilkie and A. R. Woods. [Provability of the pigeonhole principle and the existence of infinitely many primes](https://www.cs.umd.edu/users/gasarch/TOPICS/provephp.pdf). *Journal of Symbolic Logic* 53 (1988), 1235–1244. See Theorems 9, 10 and 11, and the proof of Theorem 1 for the binary-tree argument.

[2] A. Atserias. [Improved bounds on the Weak Pigeonhole Principle and infinitely many primes from weaker axioms](https://doi.org/10.1016/S0304-3975(02)00394-8). *Theoretical Computer Science* 295 (2003), 27–39.

[3] N. Nisan and A. Wigderson. [Hardness vs randomness](https://doi.org/10.1016/S0022-0000(05)80043-1). *Journal of Computer and System Sciences* 49 (1994), 149–167.

[4] E. Jeřábek. [Approximate counting in bounded arithmetic](https://doi.org/10.2178/jsl/1191333850). *Journal of Symbolic Logic* 72 (2007), 959–993.

[5] E. Jeřábek. [Approximate counting by hashing in bounded arithmetic](https://doi.org/10.2178/jsl/1245158087). *Journal of Symbolic Logic* 74 (2009), 829–860.

[6] J. R. Lee. [On expanders from the action of GL(2,Z)](https://arxiv.org/abs/1301.6296). arXiv:1301.6296 (2013, revised 2024).

[7] E. Jeřábek. [Weak pigeonhole principle, and randomized computation](https://users.math.cas.cz/~jerabek/papers/phd.pdf). Doctoral thesis, Charles University, 2005.

[8] M. Sudan, L. Trevisan and S. Vadhan. [Pseudorandom generators without the XOR lemma](https://people.csail.mit.edu/madhu/papers/1999/stv-journ.pdf). *Journal of Computer and System Sciences* 62 (2001), 236–266.

[9] S. R. Buss. [First-order proof theory of arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf). *Handbook of Proof Theory* (1998), Chapter II, especially p. 98 on the bounded graph of exponentiation.

[10] A. Berarducci and B. Intrigila. [Combinatorial principles in elementary number theory](https://doi.org/10.1016/0168-0072(91)90096-5). *Annals of Pure and Applied Logic* 55 (1991), 35–50.

[11] P. Pudlák. [The lengths of proofs](https://users.math.cas.cz/~pudlak/length.pdf). *Handbook of Proof Theory* (1998), §10.2, especially Theorem 10.2.2 and the preceding relational example.

[12] Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere and I. Tzameret. [Hard instances for strong semantic proof systems: CNFs for depth-four PC and deep instances for $\mathrm{AC}^0[2]$-Frege](https://eccc.weizmann.ac.il/report/2026/316/). ECCC TR26-316 (2026), §7.

[13] J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz and A. Sabharwal. [Bounded-depth Frege lower bounds for weaker pigeonhole principles](https://homes.cs.washington.edu/~beame/papers/wphp.pdf). *SIAM Journal on Computing* 34 (2004), 261–276.

[14] J. Håstad. [Almost optimal lower bounds for small depth circuits](https://doi.org/10.1145/12130.12132). STOC (1986), 6–20. For the stated form see J. Shafer (scribe), [$\mathrm{PARITY}\notin\mathrm{AC}^0$](https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.pdf), UC Berkeley CS294-152 (2018), Theorem 1.2.

[15] A. R. Woods. [Some problems in logic and number theory and their connections](https://web.stanford.edu/group/cslipublications/cslipublications/site/9781575867236.shtml). Ph.D. thesis, University of Manchester, 1981. Reprinted in *Studies in Weak Arithmetics*, vol. 2.

[16] J. H. Bennett. *On spectra*. Ph.D. thesis, Princeton University, 1962.

[17] H. Gaifman and C. Dimitracopoulos. Fragments of Peano's arithmetic and the MRDP theorem. In *Logic and Algorithmic*, Monographies de l'Enseignement Mathématique 30 (1982), 187–206.

[18] D. G. Cantor. [On arithmetical algorithms over finite fields](https://doi.org/10.1016/0097-3165(89)90020-4). *Journal of Combinatorial Theory, Series A* 50 (1989), 285–300.

[19] W.-D. Li, M.-S. Chen, P.-C. Kuo, C.-M. Cheng and B.-Y. Yang. [Frobenius additive fast Fourier transform](https://arxiv.org/abs/1802.03932). arXiv:1802.03932 (2018).

[20] E. Jeřábek. [Dual weak pigeonhole principle, Boolean complexity, and derandomization](https://doi.org/10.1016/j.apal.2003.12.003). *Annals of Pure and Applied Logic* 129 (2004), 1–37.

[21] G. A. Margulis. [Explicit constructions of concentrators](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=925&wshow=paper). *Problems of Information Transmission* 9 (1973), 325–332.

[22] O. Gabber and Z. Galil. [Explicit constructions of linear-sized superconcentrators](https://doi.org/10.1016/0022-0000(81)90040-4). *Journal of Computer and System Sciences* 22 (1981), 407–420.

[23] L. de Moura and S. Ullrich. [The Lean 4 theorem prover and programming language](https://doi.org/10.1007/978-3-030-79876-5_37). CADE 28, Lecture Notes in Computer Science 12699 (2021).

[24] The mathlib Community. [The Lean mathematical library](https://doi.org/10.1145/3372885.3373824). *Certified Programs and Proofs* (2020).

[25] Shogo Saitou and Mashū Noguchi. [Formalized Formal Logic](https://github.com/FormalizedFormalLogic/Foundation/tree/14119ba5988abb0b18853362c94f7cde76673b50). Foundation, Lean library, revision 14119ba5.

[26] Chris Bailey. [Nanoda](https://github.com/ammkrn/nanoda_lib). External kernel for Lean 4, Rust implementation.

[27] J. Paris and A. Wilkie. [Counting problems in bounded arithmetic](https://doi.org/10.1007/BFb0075316). In *Methods in Mathematical Logic*, Lecture Notes in Mathematics 1130 (1985), 317–340.

[28] J. Krajíček. [Bounded Arithmetic, Propositional Logic, and Complexity Theory](https://doi.org/10.1017/CBO9780511529948). Cambridge University Press, 1995.

[29] A. Maciel, T. Pitassi and A. R. Woods. [A new proof of the weak pigeonhole principle](https://doi.org/10.1006/jcss.2002.1830). *Journal of Computer and System Sciences* 64 (2002), 843–872.

[30] N. Nisan. [Pseudorandom bits for constant depth circuits](https://doi.org/10.1007/BF01375474). *Combinatorica* 11 (1991), 63–70.

[31] A. R. Woods and Ch. Cornaros. [On bounded arithmetic augmented by the ability to count certain sets of primes](https://doi.org/10.2178/jsl/1243948322). *Journal of Symbolic Logic* 74 (2009), 455–473.
