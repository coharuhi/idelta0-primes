# A sieve in bounded induction and the gap to unbounded primes

Research note, 12 December 2026

## The target and the partial result

Let $\Omega(n)$ count prime factors with multiplicity. There is a useful exact target. Over $I\Delta_0$, the following are equivalent as provability questions.

1. Primes are unbounded.
2. For **some fixed standard** $k$, the integers $n$ satisfying $\Omega(n)\le k$ are unbounded.

Indeed a greatest prime $P$ would force every such $n$ to be at most $P^k$. This implication uses only the factorization of one integer.

Here is what I can obtain. Write $H=\lfloor\log_2 x\rfloor$. For each fixed rational $0<\alpha<1$, put $z=2^{\lfloor H^\alpha\rfloor}$. Pure $I\Delta_0$ proves, for all sufficiently large $x$, that

$$
 \exists n\ \bigl(x<n\le x+z^{262144}\ \land\ \forall p\le z\ (p\text{ prime}\Rightarrow p\nmid n)\bigr). \tag{1}
$$

In fact the avoided residues can depend on the prime. A fixed number of residues per prime is also possible, provided at least one class is left at each prime, with a changed constant. For example, the same method gives simultaneous bounds for the prime factors of $n$ and $n+2$.

Consequently, for each fixed rational $\varepsilon>0$, pure $I\Delta_0$ proves that all sufficiently large $x$ admit an integer

$$
 x<n\le x+x^\varepsilon,\qquad \Omega(n)\le H^\varepsilon. \tag{2}
$$

Choose $1-\alpha<\varepsilon$ in (1). Then $z^{262144}\le x^\varepsilon$ eventually and $\Omega(n)\lfloor H^\alpha\rfloor\le H+1$. The upper endpoint can be made $x+x^\delta$ for a separate, arbitrarily small fixed positive $\delta$. Comparisons with rational powers mean comparisons after raising to a fixed integer power. No real functions are added to the language.

**The gap to the full problem.** The number $H^\varepsilon$ in (2) is unbounded, however small the fixed $\varepsilon$. I have not reached the fixed $k$ in the target or constructed a countermodel. Equivalently, it would suffice to find an unbounded set of $n$ whose least prime factor exceeds $n^\eta$ for a single fixed rational $\eta>0$. This forces $\Omega(n)<1/\eta$, and primes themselves meet this test for $\eta=1/2$. The bound in (1) gives a variable exponent tending to zero.

Sections 1–7 prove the sieve and (1)–(2). Section 8 shows what we can require of a countermodel if one exists. Section 9 gets an unconditional result on primes at which prescribed positive integers become squares. Section 10 uses the same idea to embed a real closure into a residue field in an elementary extension. I do not know the priority of these results. The arguments have not been formally verified.

## 1. Local theorem and proof strategy

Let $s\ge1$ be a fixed integer, $F=64s$, $C=64F^2$, $N=z^C$, $L=\lfloor\log_2 N\rfloor$. For every prime $p\le z$, let $B_p$ be at most $s$ distinct residues, fewer than $p$. Membership is given by any fixed bounded formula with arbitrary parameters. No list of these sets is assumed to exist. Put

$$
 S=\{1\le i\le N:\ \forall p\le z\ (p\text{ prime}\Rightarrow i\bmod p\notin B_p)\}.
$$

**Local theorem.** For each fixed positive integer $K$, $I\Delta_0$ proves that for all sufficiently large $z$,

$$
 z^{\lceil(\lfloor\log_2 z\rfloor)^{1/K}\rceil}\text{ exists}
 \quad\Longrightarrow\quad S\ne\varnothing . \tag{3}
$$

In fact the proof gives a fixed $c_s$ such that under the same hypothesis there is no bounded-definable injection of $S$ into $[\lfloor N/L^{c_s}\rfloor]$, where $[a]=\{0,\ldots,a-1\}$. This is a schema for fixed formulas with parameters. For (1), choose $K$ so $\alpha(1+1/K)<1$. The required power at $z$ lies below $2^H\le x$. Take $B_p=\{-x\bmod p\}$ and $n=x+i$. For the pair $n,n+2$ take the two residues $-x,-x-2$, which coincide at 2, and use $s=2$.

The sieve uses even truncations of inclusion-exclusion in bands of primes, as in Brun's method [4]. The proof has to avoid three potential uses of unjustified counting.

* A row can have an enormous number of forbidden divisors, especially when the residues have arbitrary parameters. Toggling one prime pairs terms of opposite signs without counting those divisors.
* Inserting another prime into a product changes the number of row choices. A comparison with a second, independent row makes the error at most a constant times $N$ per selected product. The products are small enough to bound all these errors by explicit addresses.
* The proof combines inequalities by adjoining and retaining common summands. Only at the last step does it invoke a pigeonhole theorem.

We work in any model of $I\Delta_0$ at infinite $z$. All bounds implicit in $O$ have standard constants, allowed to depend on $s$. Compactness then gives the assertion above a standard threshold. The only sums used as numerical operations have length polynomial in $L$, or are short relative to some other existing parameter, using Paris, Wilkie and Woods [1, Theorems 9 and 10]. We use their short iteration result for polynomially many steps on states of size polynomial in $L$.

The prime factors of a single integer $d\le N^{O(1)}$ can be listed with repetition using $O(L)$ bits. A self-delimiting binary code for each factor costs a constant times its bit length, and the sum of the lengths is at most twice $\log_2 d$. Adjoin the least prime divisor at each step of a bounded strong induction on $d$. One can check a proposed sorted list by requiring primality, the bound $p\le d$ and the correct multiplicity for every prime $p\le d$. Multiplicities are short sums and valuations use the bounded partial power graph. Conversely a specified sublist of the factors gives an actual divisor by bounded induction, retaining a divisor of $d$ with the specified valuations at each step. These observations justify the operations on individual products below.

## 2. Bookkeeping with explicit injections

Disjoint sums are tagged, and $aX$ means $[a]\times X$. An arrow always means an explicitly bounded-definable injection. Each construction below has a formula of fixed depth independent of $z$.

Call a set small for the purposes of this proof if it has an explicit injection into $[NL^c]$ for some standard $c$. Write $W=L^2$, $M=WN$. For small sets write $X\preceq Y$ if there is an injection

$$
 MX\ \sqcup [b]\ \longrightarrow\ MY\ \sqcup[b]\ \sqcup[e],
 \qquad b\le N^2 L^c,\qquad e\le N^{3/2}L^c \tag{4}
$$

for some standard $c$. Nonintegral quantities such as $N^{3/2}$ can be replaced by their ceilings. We allow a different fixed $c$ at each of a fixed number of stages. For families indexed by a polynomial in $L$, the injections and size bounds have to be uniform.

Here are the only rules used for (4).

* An ordinary injection implies $\preceq$. One may add polynomially many uniformly given comparisons, or multiply comparisons by integers bounded by a polynomial in $L$. Use disjoint tags. Common and error lengths can be summed by short sums or replaced by uniform bounds.
* A common structured set on both sides can be moved into the common integer summand if its addresses fit in the permitted bound. Embed it into an interval, then add the complement of the image on both sides by the identity. Membership and inverse lookup use bounded search. **The common summand stays in (4).**
* For example, one can chain $X\preceq Y$ and $Y\preceq Z$ by taking their disjoint sum and moving the two copies of $MY$ into the common summand. A long telescoping sum is implemented simultaneously by retagging copies. It never requires following a chain of arrows for a nonstandard number of steps.

Below all the sets declared small will have the required embeddings. The rule about a common summand also applies at intermediate sizes before (4) is established. We never infer $X\to Y$ from $X\preceq Y$.

## 3. Prime bands with inexpensive single incidences

Set $b_0=\lceil\log_2 z\rceil$ and use $b_{j+1}=\lfloor(1-1/F)b_j\rfloor$ until the first $J$ with $b_J<4096s^2$. Band $j$, for $0\le j<J$, contains the primes at most $z$ in $(2^{b_{j+1}},2^{b_j}]$. The remaining primes, at most $2^{b_J}$, are called the base primes. Their number and product are bounded by standard constants. There are $J=O_s(\log L)$ bands. Indeed $F$ steps at least halve the current upper bound. This uses just the fixed rational inequality $(1-1/F)^F<1/2$.

Put $r_j=4+2j$. Any product of distinct primes using at most $r_j$ per band, together with any subset of base primes, has size at most $N^{1/4}$. In detail,

$$
 \sum_{j<J} r_j b_j \le (4F+2F^2)b_0
 \le 3F^2 b_0 \le (6/64)L.
$$

One can prove the first bound by telescoping the potential $((4+2j)F+2F^2)b_j$ from one index to the next. The drop is at least $(4+2j)b_j$. The fixed base product fits in the remaining margin. All products used for these choices therefore exist by bounded induction.

Write $E_j$ for the pairs $(i,p)$ with $1\le i\le N$, $p$ in band $j$, and $i\bmod p\in B_p$. We first prove the following unscaled comparison for a common padding length $b=O(WN)$,

$$
 4W E_j\ \sqcup [b] \ \longrightarrow\ [WN]\ \sqcup[b]. \tag{5}
$$

This does not use a prime-counting estimate or (3).

Fix a band, abbreviate $a=128s$, $b'=b_{j+1}$, $b''=b_j$, $D=2^{b'}$, $T=2^{b''}$ and $m=(a-1)b'$. Give every occurrence of a prime $p$ in an integer's factorization $\lfloor\log_2(p^a)\rfloor$ slots. The exponent $a$ is fixed. An integer $n$ has at most $a\log_2 n$ slots and at least $(a-1)\log_2 n$, since each factor is at least 2. Equivalently one can multiply the dyadic inequalities along the individual factorization, giving the corresponding integer upper and lower bounds.

Let $E'_j$ consist of $(p,k)$ with $p$ in this band, $1\le k\le\lfloor T/p\rfloor$. Give each such pair $m$ slots in row $kp$ of the array $1,\ldots,T$, using the first occurrence of $p$. The other slots accommodate the following disjoint contribution. Put $\ell=\lceil\log_2(256s)\rceil$. Take $T/D$ copies of rows $D/2^\ell<n\le D$ and use $(a-1)(b'-\ell)$ slots per row. Every prime power $q$ occurring in those rows is at most $D$. Send its occurrence at row $n$ in copy $c$, numbered from zero, to the same prime-power block in row $n+q c\lfloor D/q\rfloor$ of the large array. This lies at most at $T$ and is invertible by division after reading $q$ from the target slot. All these blocks are disjoint from the band blocks.

Thus with $B=T(1-2^{-\ell})(a-1)(b'-\ell)$ we have

$$
 m E'_j\sqcup [B]\longrightarrow [Ta(b''+1)] .
$$

Write the latter interval as $[B]\sqcup [T\Delta]$ where

$$
 \Delta=a(b''+1)-(1-2^{-\ell})(a-1)(b'-\ell)
 \le m/(24s).
$$

For verification, $\Delta/(ab'')$ is at most $1/F+1/a+2^{-\ell}+(\ell+2)/b''$. Use $\ell\le 8s$, $b''\ge4096s^2$ and $m/(ab'')>0.96$.

For each prime and each of its at most $s$ forbidden residues the number of rows through $N$ is at most $4\lfloor N/T\rfloor\lfloor T/p\rfloor$. This follows by covering the rows with $\lceil N/T\rceil$ consecutive blocks and using $\lceil T/p\rceil$ per block. The rank within each progression and its inverse are explicit. Therefore $E_j$ embeds into $4s\lfloor N/T\rfloor$ copies of $E'_j$.

Take $16s\lfloor N/T\rfloor\lceil W/m\rceil$ copies of the displayed injection for $E'_j$. They accommodate $4WE_j$. The excess on the target side beyond the common padding is at most

$$
 16s(N/T)\lceil W/m\rceil\, Tm/(24s)
 \le (2/3)N(W+m)\le WN,
$$

since $m=O_s(L)$ and $W=L^2$. The total padding is $O_s(WN)$ as $B/m=O(T)$. This proves (5).

## 4. Events and cancellation inside a row

Say a prime is hit at row $i$ if $i\bmod p\in B_p$. For a subset $I$ of the bands needed below, define $U_I$ by the following rule. Take a row $1\le i\le N$ with no base hit. In each band $j\in I$,

* if there are no hits, use one empty choice,
* otherwise choose $r_j$ distinct hit primes **excluding the least hit** in the band.

An element consists of the row and all these choices. When a required choice cannot be made there is no such element. We only need prefixes, all bands and these sets with one band omitted. Let $U$ refer to all bands.

For $j\notin I$ put $T_k=T_k(I,j)$ equal to $U_I$ with an extra selection of $k$ distinct hits in band $j$, this time allowing the least. We use $0\le k\le r_j$. Thus $T_0=U_I$. The following comparisons are ordinary injections.

$$
 T_0\longrightarrow U_{I\cup\{j\}}\sqcup T_1,\qquad
 U\longrightarrow S\sqcup\bigsqcup_{j<J} T_{r_j}(\text{all except }j,j). \tag{6}
$$

For the first, distinguish no hit in band $j$ from at least one, in which case mark the least. For the second, a row of $U$ with hits has a first band with hits. Retain the $r_j$ choices there as the marked set and keep all other data. A hit-free row belongs to $S$.

We also need the signed expansion of $T_k$. Retain the marked $k$ hits. Allow any subset of base hits, and in each band of $I$ any subset of at most $r_i$ hits. Use parity of the total number of selected base and $I$ primes to give a sign. Do not count the marked $k$ in this sign. Let the resulting positive and negative sets be $P_k,Q_k$. Then

$$
 P_k\ \longleftrightarrow\ Q_k\sqcup T_k \tag{7}
$$

is an explicit bijection. In the base group toggle the least hit, if any. In each truncated group a least hit can be toggled unless it is absent from the selection and the selection is already full. Use the first group in which the toggle is possible. This is an involution on the paired terms, since the decision for earlier groups is unchanged and the same toggle remains possible. The unpaired terms are precisely $T_k$, all positive since $r_i$ is even. This is also valid with independent tags or with a restriction on the marked primes. In particular no count of all the hits in a row is needed. A least hit is found by bounded search.

### Size of the addresses

The subsets can be encoded by a squarefree product $d$, with the roles of the primes determined by their bands. For a fixed row the actual residue for each selected prime is unique. To count the possible records without listing rows, give each selected prime one of the $s$ colors indicating the rank of the chosen residue among its forbidden classes. These records are tuples $(d_1,\ldots,d_s)$ of pairwise coprime squarefree products with $d=\prod d_i\le N^{1/4}$. Empty colors give 1. Uniqueness of factorization recovers every selected prime and its color. The extra distinction of a largest marked prime in the argument below is determined by the product.

For fixed colors, the row is in one residue class modulo $d$ by the Chinese remainder theorem. The theorem here follows by adjoining one prime at a time by Bézout's identity, with all prefix moduli bounded by $d$. One may also locate the unique residue by bounded search. There are at most $N/d+1$ possible rows. Their ranks use division with remainder and an inverse progression formula. For $d=1$ there is just the unrestricted row interval.

For completeness, put $l_i=\lfloor\log_2 d_i\rfloor$ and $l=\sum l_i$. There are at most $(L+1)^s$ length vectors. For a given vector, the low binary parts of the $d_i$ pack into $l$ bits, with $2^l\le d\le N^{1/4}$. Allowing the progression rank costs at most $2N/2^l$ choices. This embeds all signed sets, unpaired sets and marked sets above into intervals of size $O_s(N(L+1)^s)$. The records alone fit in $O_s(N^{1/4}(L+1)^s)$. This proves smallness wherever needed, even if a single row has too many divisors for a list. A marked prime in (5) with no other data also has such an encoding.

## 5. The comparison that supplies the sieve bound

For every $I,j,k$ as above with $k<r_j$ we claim

$$
 4 T_{k+1}\preceq T_k . \tag{8}
$$

First compare $[N]\times T_{k+1}$ with a subset $R$ of $E_j\times T_k$. In the latter the independent row of $E_j$ hits a prime $p$ **larger** than every marked prime of $T_k$, with no condition of that kind when $k=0$. The signed expansions correspond prime for prime. On the left set aside the largest of the $k+1$ marked primes as $p$. On the right put it on the independent row. All other selected primes have product $d$, coprime to $p$. Both expansions use the same sign and the same set of colored records with $dp\le N^{1/4}$.

For any one such record let $c_m$ be the number of row choices modulo the specified product $m$, calculated from its unique residue class. Thus $|c_m-N/m|\le1$. The left and right multiplicities are the explicit integers

$$
 N c_{dp}\quad\text{and}\quad c_p c_d.
$$

They differ by at most $4N$, by direct multiplication. Within the record identify the common initial part by rank, using the progression ranks in Section 4. For a positive record send the left side to the right, and for a negative one the right to the left. Send unmatched source ranks to the record together with an offset below $4N$. This costs at most $O_s(N^{5/4}(L+1)^s)$ extra positions by the encoding of records alone.

Here is the signed bookkeeping explicitly. For the two expansions labelled left and right we have constructed

$$
 P_{\rm left}\sqcup Q_{\rm right}\longrightarrow
 P_{\rm right}\sqcup Q_{\rm left}\sqcup[\text{error}].
$$

Apply (7) on both sides. The toggle in the right expansion respects the restriction on $p$, as the marked primes do not change. The two negative sets now occur on both sides. Put them into the common padding using their embeddings of size $N^2 L^{O_s(1)}$. This gives the desired comparison from $[N]\times T_{k+1}$ to $R$ with padding and error, **without** cancelling those sets.

Take $4W$ disjoint copies and include $R$ into $E_j\times T_k$. Apply (5) with $T_k$ carried as an independent tag. Its additional common padding is at most $O(WN)$ times the address bound for $T_k$. The result is (8) with $M=WN$ and the error allowed in (4). All maps are uniform in $I,j,k$. The extra row is used only once per comparison and the same scale $M$ works throughout.

## 6. Combining the bands

Every calculation in this section denotes disjoint sums of the comparisons (4). For example (8) summed for $k=0,\ldots,r_j-1$ with multiplicities $4^k$ gives

$$
 4^{r_j}T_{r_j}\preceq T_0.
$$

The intermediate terms on the two sides have identical tags after relabelling and go into the common padding. By (6) and (8) at $k=0$ we also have

$$
 4T_0\preceq 4U_{I\cup\{j\}}\sqcup T_0,\qquad
 2T_0\preceq 4U_{I\cup\{j\}} .
$$

For the second comparison put the common $T_0$ into the padding and restrict the remaining source from three copies to two. We keep the factor two on the left. There is no division rule in (4).

Write $V_j=U_{\{0,\ldots,j-1\}}$, with $V_J=U$. Summing $2V_j\preceq4V_{j+1}$ with multiplicities $2^j$ gives $2V_0\preceq 2^{J+1}U$. Also put $D_j=T_{r_j}(\text{all except }j,j)$. We have shown

$$
 2\cdot4^{r_j}D_j\preceq4U.
$$

For $J>0$ put $A=4^{r_{J-1}}$. Multiply these comparisons by $A/4^{r_j}$ and add. Since $\sum_j4/4^{4+2j}<1$ we get

$$
 2A\bigsqcup_j D_j\preceq AU.
$$

The geometric estimate uses only short sums. Thus $2AU\preceq2AS\sqcup AU$ by (6), and moving the common copies into the padding gives $AU\preceq2AS$. Combining with the estimate from $V_0$ proves

$$
 2A V_0\preceq 2^{J+2} A S . \tag{9}
$$

All multiplicities and numbers of terms here are polynomial in $L$, since $J=O_s(\log L)$ and $r_j=4+2j$. The maps are uniform and (9) is a fixed-depth combination of simultaneous sums. No formula of depth $J$ was used.

There is an ordinary injection from $[\lfloor N/C_0\rfloor]$ to $V_0$ for a fixed standard $C_0$. Choose a permitted residue at each base prime, apply the Chinese remainder theorem and take this one progression. The product of all integers from 1 to $2^{4096s^2}$ is an extravagant but sufficient standard bound for the modulus. The large size of this fixed integer has no bearing on the use of induction at infinite $N$.

In particular, if $S$ is empty, the padded comparison (9) supplies a bounded-definable injection

$$
 [b+d]\longrightarrow [b],\qquad
 b\le N^2 L^{O_s(1)},\qquad d\ge N^2/L^{O_s(1)}. \tag{10}
$$

Indeed the source outside the padding contains $2AM\lfloor N/C_0\rfloor$ positions, whereas the error is at most $N^{3/2}L^{O_s(1)}$. Absorb the error into $b$ and restrict the source, adding $N^2$ to both sides if necessary. The same conclusion holds given a bounded injection $S\to[\lfloor N/L^{c_s}\rfloor]$ for sufficiently large fixed $c_s$, because $2^{J+2}$ is at most a fixed power of $L$.

**Everything through (10) holds in pure bounded induction.** In particular this is a construction of a specific compression from a covering system, independent of any large-number assumption or prime-counting axiom.

## 7. Ruling out compression at a smaller scale

Here is the local pigeonhole argument, included to make its use of large numbers precise. It follows Paris, Wilkie and Woods [1] and Atserias [2]. The same argument applies to any fixed bounded formula defining (10), with parameters.

Suppose $h=\lfloor\log_2 z\rfloor$, $t=\lceil h^{1/K}\rceil$ and $Z=z^t$ exists. A bounded-definable function on states below $z^D$, with $D$ fixed, can now be iterated for $h^D$ steps, or any other fixed polynomial in $h$. Indeed one can record $t+1$ states in a fixed power of $Z$ using binary blocks of width $O_D(h)$. Totality and uniqueness for every shorter transcript follow by bounded induction. Iterate that construction a **fixed** number $m$ of times. At the next level store at most $t+1$ endpoints of blocks of at most $t^m$ steps, testing each transition by the preceding formula. Use full blocks and a possible shorter last block. This gives a bounded formula with the iteration recurrence through $t^{m+1}$ steps. Choose the fixed depth large enough for the desired polynomial. The same proof allows a dependence on the step index, by carrying the index in the state.

Suppose $f:[b+d]\to[b]$ in (10) is injective. After restriction take $0<d\le b$. Define

$$
 g(i)=
 \begin{cases}
 f(i)&i<b+d,\\
 i-d&i\ge b+d.
 \end{cases}
$$

This is injective and preserves $[b]$. It takes $[b+jd]$ into $[b+(j-1)d]$ for $j\ge1$. Thus $\lceil b/d\rceil$ steps give an injection $u:[2b]\to[b]$. The number of steps is polynomial in $h$, and all the states are polynomial in $z$.

For clarity, we spell out the rest of the diagonal argument. The map

$$
 v(i)=b\lfloor i/(2b)\rfloor+u(i\bmod 2b)
$$

is injective and sends $[2^j b]$ into $[2^{j-1}b]$ for $j\ge1$. With $a=\lceil\log_2 b\rceil$, iterating $a$ times and restricting gives an injection $F:[b]^2\to[b]$. Decode a pair by bounded search, using $(0,0)$ for unused codes. For $c<b$, let $D_j(c,w)$ be the result of starting at $c$ and taking the child specified by each of the $j$ bits of $w<2^j$, most significant first. These paths for $j\le a$ are available by the very same iteration argument.

Every bounded-definable $G:[2^a]\to[b]$ has a root code $c$ with $D_a(c,w)=G(w)$ for every $w$. Prove by induction on $j\le a$ that every aligned block of $2^j$ inputs has a root of depth $j$ giving $G$ on that block. At zero take the value of $G$. At the next step combine the two roots using $F$. All the quantifiers are bounded. Apply this to

$$
 G(w)=(D_a(\min(w,b-1),w)+1)\bmod b.
$$

Evaluating at the root code gives a contradiction since $b>1$. This proves (3), including the stronger assertion about injections of $S$, and hence (1) and (2).

The proof uses the available power only for paths of large states. When $z$ is a fixed positive power of $x$, the mere existence of $x$ supplies only a fixed number of states of that size. The depth of the displayed construction would then have to grow with the input. Bounded induction is a schema over fixed formulas and does not justify such a change of depth.

## 8. Uniform avoidance and the consequences of a greatest prime

There is a useful stronger way to test this sieve. Here $C=262144$ unless several forms are being tested at once.

**Extra exclusions at large primes.** In (3) one may also exclude one specified residue at each prime in a bounded-definable set $E$ of primes above $z$, provided there is a bounded-definable injection of $E$ into $[\lfloor\sqrt z\rfloor]$. All formulas are fixed, with parameters. For if every survivor is hit, send it to the address of its least such prime together with its rank in the progression. There are at most

$$
 \lfloor\sqrt z\rfloor(\lfloor N/z\rfloor+1)<N/L^{c_s}
$$

available addresses, contradicting Section 7. A fixed number of classes at each extra prime also works, by adding a fixed tag.

In particular, for $m\ge1$, $0\le a<m$, $\gcd(a,m)=1$, and $w\ge1$ with $\lfloor\log_2 w\rfloor\le\lfloor\sqrt z\rfloor$, we get

$$
 \exists i\quad 1\le i\le z^C,\qquad
 \gcd(a+mi,w)=1,\qquad
 p\mid a+mi\ \Longrightarrow\ p>z\quad(p\text{ prime}). \tag{11}
$$

Indeed, a prime not dividing $m$ excludes precisely one residue of $i$, and a prime dividing $m$ excludes none. Rank the distinct prime factors of $w$ in its individual factorization. The restriction on $w$ suffices for the extra exclusions. The same proof works with arbitrary $a\ge0$ coprime to $m$.

### How large a cutoff works simultaneously?

In a model of $I\Delta_0$, let $\mathcal D_K$ consist of $z\ge2$ for which the power in (3) exists, together with $0,1$. Put $\mathcal D=\bigcup_{K\ge1}\mathcal D_K$, taking the union over standard $K$. These are initial segments closed under successor and fixed positive integer powers. For example, at an infinite $z$, the required number of binary digits for the power at $z^j$ is at most a fixed multiple of the number at $z$ for fixed $j,K$. A fixed power of the old witness therefore suffices. Working with binary lengths here uses only the bounded partial power graph and monotonicity.

Suppose $P$ is a greatest prime. Then $P$ is infinite and $P\notin\mathcal D$. Otherwise apply (3) at $z=P$, forbidding $-P$ modulo each prime. The resulting integer $P+i>1$ has a prime divisor and none is possible.

Write $H=\lfloor\log_2 P\rfloor$. For every $w\ge1$ in the model,

$$
 \lfloor\log_2 w\rfloor<H^2 .
$$

Otherwise $2^{H^2}$ exists, and a fixed power of it supplies $P^H$, contrary to $P\notin\mathcal D_1$. Thus for every $z\ge H^4$ the size restriction on $w$ in (11) is automatic.

Set

$$
 k=2^{\lfloor\sqrt{\lfloor\log_2 H\rfloor}\rfloor},
 \qquad X_0=2^{\lfloor H/k\rfloor}.
$$

Here $k$ is infinite and $k^j<H$ for each fixed positive integer $j$. For $H^4\le y\le P$ we have the exact external test

$$
 y\notin\mathcal D
 \quad\Longleftrightarrow\quad
 \lfloor\log_2 y\rfloor>H^\alpha
 \quad\text{for every standard rational }0<\alpha<1. \tag{12}
$$

If the inequality fails, choose $K$ with $\alpha(1+1/K)<1$. The available $2^H$ supplies the required power for $y$. Conversely, if $y\in\mathcal D_K$ while all the inequalities hold, choose $\alpha$ with $\alpha(1+1/K)>1+1/(2K)$. The power at $y$ supplies the one for $P\in\mathcal D_{2K}$, a contradiction. In particular $H^4\in\mathcal D$ and $X_0\notin\mathcal D$.

**Conclusion in every such model.** Given any parameter bound $B$, there is a single $Y\in[H^4,X_0]$ outside $\mathcal D$ such that (11) works for every $H^4\le z\le Y$ and all $m,a,w\le B$ satisfying its elementary conditions. There is no requirement that $B$ be polynomial in $P$.

To prove this, maximize $Y\le X_0$ satisfying the assertion about (11), with the parameter bound fixed. This is a bounded formula, and it holds at $H^4$ by (3) and the extra exclusions. If its maximum were in $\mathcal D$, its successor would also be there. That successor is at most $X_0$ and satisfies (11) by the same argument. This contradicts maximality. The maximization never tests membership in the external cut.

For any fixed finite list of versions of the sieve with different formulas and fixed numbers of forbidden classes, one can take the conjunction before maximizing. For instance, for a fixed admissible pattern of shifts, meaning that the shifts miss at least one class at each prime, every translate up to the prescribed bound has a further shift of at most $Y^{262144s^2}$ making all $s$ values free of prime factors at most $Y$ and coprime to a prescribed $w\le B$. Here the number of forbidden classes is at most $s$ also at the extra primes.

### One cutoff for all parameters in a possible countermodel

**If there is any countermodel, there is one with the following simultaneous properties.**

* There is a greatest prime $P$, and every element is below $P^j$ for some standard $j$.
* There is one $Y\le X_0$ satisfying the right side of (12). For every standard positive integer $j$ we have $Y^j<P$.
* For every $m\ge1$, $a\ge0$ coprime to $m$ and $w\ge1$, there is an $i$ with $1\le i\le Y^C$ such that

$$
 a+mi\ \text{is a product of primes in }(Y,P]\ \text{that do not divide }w. \tag{13}
$$

The empty product is allowed. All the versions of the sieve for fixed bounded formulas, including the no-injection version with a fixed candidate injection formula, can hold simultaneously at $Y$ and at $Y^j$ for every fixed positive standard $j$.

Here is a short compactness proof. In an elementary extension of the original countermodel take an element $B>P^j$ for all standard $j$. Impose on $Y$ all the standard lower bounds in (12), the upper bound $X_0$, and the sieve conclusions for each fixed formula and parameters at most $B$. Each finite list can be met by the bounded maximization just proved. For the powers, require the conclusions also at $z^j$ for the finitely many requested standard $j$ as $z$ ranges from $H^4$ through the candidate endpoint. All the tests hold at $z\in\mathcal D$ because $z^j\in\mathcal D$. For the no-injection version, the assertion that a particular bounded formula with given parameters fails to be an injection between the indicated bounded sets is itself bounded. Compactness gives a further elementary extension with a single such $Y$.

Restrict to the initial segment consisting of the elements below some standard power of $P$. It is closed under addition and multiplication. Bounded formulas with parameters in it are absolute, so bounded induction holds, $P$ remains a greatest prime, and the witnesses $i$ are still present. Every parameter in this segment is below $B$ in the extension. For a version using an extra set of primes with a rank map, include its upper bound among the parameters. This proves the assertions. Passing to this initial segment is why we only assert the simultaneous result in **some** countermodel if one exists.

In group language, for every modulus $m\ge2$ and $w\ge1$ the primes in $(Y,P]$ coprime to $mw$ generate all reduced residues by products coded in the model. In fact for a reduced representative $0\le a<m$ the product can be taken below $m(Y^C+1)$. This is an assertion about explicit integer products, without any counting theorem for finite groups. It follows at once from (13).

To see why this still falls short, take $m=1$ and $a=P^d$ for any standard positive integer $d$. Our conclusion implies a factorization

$$
 P^d<n\le P^d+Y^C,\qquad
 d+1\le\Omega(n)\le
 \frac{d(H+1)+1}{\lfloor\log_2 Y\rfloor}.
$$

The upper bound is below $H^\varepsilon$ for every standard $\varepsilon>0$. But $H/\lfloor\log_2 Y\rfloor$ is infinite and the lower bound is only standard. In this model one cannot substitute an infinite $d$, because $P^d$ would exceed every element of the model.

## 9. A simultaneous quadratic residue consequence

The freedom to prescribe residues has a consequence for primes themselves. It works even when the integers whose square roots we want are given as large parameters.

**Claim in pure $I\Delta_0$.** Fix an ordinary positive integer $r$ and rational $0<\alpha<1$, $\delta>0$. For every sufficiently large $X$ and every $1\le a_1,\ldots,a_r,w\le X$, there is a prime $p$ such that

$$
 \begin{gathered}
  2^{\lfloor(\lfloor\log_2 X\rfloor)^\alpha\rfloor}
     <p\le X^{(2^r-1)/2+\delta},\qquad
  p\equiv3\pmod4,\qquad p\nmid w,\\
  \forall i\in\{1,\ldots,r\}\quad
  \exists v\quad 0<v<p,\qquad v^2\equiv a_i\pmod p .
 \end{gathered} \tag{14}
$$

For $r=1$ the upper bound is $X^{1/2+\delta}$. There is no presumption of a general quadratic reciprocity theorem in the base theory.

### Construction

Reorder the $a_i$ nondecreasingly. Set $d=2^r$, $b_i=(r+2)2^i$, $u_i=\lfloor\sqrt{b_i^2 a_i}\rfloor$, $c=1-\sum_i u_i$. Temporarily work in a real closure of the ordered fraction field of the model. For the $d$ sign vectors put

$$
 \beta_\sigma=c+\sum_i \sigma_i b_i\sqrt{a_i},\qquad \sigma_i\in\{-1,1\}.
$$

These are distinct. At the largest differing index the term $b_i\sqrt{a_i}$ exceeds the sum of all earlier positive terms, by the ordering and the geometric choice of $b_i$. The all-plus value belongs to $[1,r+1)$ and every other value is negative, since a sign reversal costs at least $2b_1$. All the values are $O_r(\sqrt X)$ in absolute value.

Define

$$
 G(V)=\prod_\sigma(V-\beta_\sigma),\quad
 \Delta=\prod_{\sigma<\tau}(\beta_\sigma-\beta_\tau)^2,\quad
 F(t)=-\prod_\sigma(1-4t\beta_\sigma).
$$

All coefficients and $\Delta$ are integers of the model, with the usual signed interpretation. Indeed before specialization each expression is a fixed polynomial invariant under changing the sign of any individual formal square root. Thus every such variable occurs to even powers only. These identities also hold after reduction in any odd characteristic with arbitrary choices of the square roots in a splitting field. We have $\Delta>0$ bounded by a fixed power of $X$.

For $t\ge1$ precisely one factor of the last product is negative. Hence

$$
 1<F(t)\ll_r t^d X^{(d-1)/2},\qquad F(t)\equiv-1\pmod4.
$$

The saving of one half in the exponent comes from the bounded all-plus value. The real closure here only verifies signs and size for fixed polynomial identities. The actual coefficients, input and value all use a fixed number of ordinary arithmetic operations and bounded square-root searches in the model.

### Finding the prime

Put $z=2^{\lfloor(\lfloor\log_2 X\rfloor)^\alpha\rfloor}$. At any prime $q$, the polynomial $F$ is nonzero modulo $q$ because $F(0)=-1$. Its roots exclude at most $d$ classes, and zero always remains available. The elementary degree bound holds over the residue field by division by a linear factor, repeated only a fixed number of times.

Apply (3) with $s=d$ and the extra exclusions of Section 8 for the primes dividing $w\Delta$ above $z$. The number of these is bounded by $O_r(\log X)<\sqrt z$, using the individual factorization. The local power exists by the choice of $\alpha$. We obtain $1\le t\le z^{262144d^2}$ with $F(t)$ free of prime factors at most $z$ and coprime to $w\Delta$. In particular $F(t)\le X^{(d-1)/2+\delta}$ for infinite $X$.

At least one prime divisor $p$ of $F(t)$ is $3$ modulo 4, by multiplying the residues of its individual factors. For this $p$, $4t$ is invertible and $G$ has the root $(4t)^{-1}$ in the residue field. The discriminant is nonzero modulo $p$, so the signed sums for any choice of square roots in a splitting field are distinct. In particular none of the $a_i$ is zero modulo $p$.

For a direct verification that each square root lies in the residue field, form the fixed polynomial

$$
 J_i(V)=\sum_\sigma \sigma_i\sqrt{a_i}
              \prod_{\tau\ne\sigma}(V-\beta_\tau).
$$

Again changing the sign of any formal square root just permutes the terms, so its coefficients are in the base ring. At the root $v=(4t)^{-1}=\beta_\sigma$ of $G$ one has

$$
 J_i(v)/G'(v)=\sigma_i\sqrt{a_i}.
$$

The denominator is nonzero. The left side belongs to the residue field and proves (14). This computation uses neither exponentiation by $p$ nor a count of the multiplicative group.

### Consequence for a countermodel

Take the simultaneous model of Section 8. Now the list of positive $a_i$ and $w$ may be arbitrary in the model. With $z=Y$ the same argument works because $w\Delta$ belongs to the model and its binary logarithm is below $H^2$. The required fixed-degree sieve with the extra exclusions was included in the simultaneous conditions. Thus for **each** finite list there is a prime in $(Y,P]$ as in (14) with the upper bound replaced by $P$.

The construction also gives simultaneous nonsquares. In the residue field at a prime $p\equiv3\bmod4$, $-1$ is not a square, by the following bounded descent. Otherwise take a representative $0<x<p$ of a square root and use $x^2+1$ to find the least $m$ with $1\le m<p$ and $mp=u^2+v^2$. Such representations have $|u|,|v|<p$. If $m>1$, take centered residues $u',v'$ modulo $m$. Then $u'^2+v'^2=mn$ with $0\le n\le m/2$. Zero would force $m\mid p$. Otherwise

$$
 np=\left(\frac{uu'+vv'}m\right)^2+
     \left(\frac{uv'-vu'}m\right)^2,
$$

where both quotients are integers, contradicting minimality. So $m=1$, impossible modulo 4. In consequence every $-a_i$ is a nonsquare at the chosen prime. The quantifiers matter here. A fixed finite list is allowed, and a single list containing all positive integers through $P$ is not supplied by the proof.

## 10. A field-theoretic condition on a countermodel

There is a stronger structural conclusion. Write $\mathbb Z(M)$ for the signed integers of a model $M$, $K$ for their ordered fraction field, and $R$ for a real closure of $K$.

**If a countermodel exists, we can take the model $M$ of Section 8, an elementary extension $M\prec M'$, and a prime $p<P$ in $M'$ with $p\equiv3\bmod4$ and $Y^j<p$ for every standard positive $j$, such that the reduction map on $\mathbb Z(M)$ extends to a field embedding**

$$
 R\ \hookrightarrow\ \mathbb Z(M')/p\mathbb Z(M'). \tag{15}
$$

In particular for $a,b\in\mathbb Z(M)$, $a<b$ holds precisely if the image of $b-a$ is a nonzero square in that residue field. The residue field has characteristic zero externally, since $p$ exceeds every standard integer. The prime is in the extension. It cannot itself belong to $M$, as it divides no nonzero integer of $M$.

### Real roots give modular roots beyond the cutoff

Consider a fixed-degree nonconstant separable $f\in\mathbb Z(M)[V]$ with a root in $R$. Given $w\ge1$ in $M$, there is a prime $Y<p<P$, $p\equiv3\bmod4$, avoiding $w$, at which $f$ has a root.

To see this, give $f$ positive leading coefficient. There is an interval immediately to the left of its largest real root on which $f$ is negative. The field $K$ is dense in $R$. Indeed, by Shepherdson's integer-part theorem [3], applicable since $M$ satisfies open induction, one can take integer parts in $\mathbb Z(M)$. To find a fraction in an interval, first take a positive integer larger than twice the reciprocal of its width, then take an integer in the enlarged interval. Choose $A/B$ in the negative interval with $B>0$. Put

$$
 h(U)=B^{\deg f}f((A+U)/B),\qquad h_0=h(0)<0 .
$$

Choose a positive integer $D$ divisible by $4|h_0|$ so large that $h(Dt)>|h_0|$ for all $t\ge1$. This only needs a fixed-degree polynomial bound. For example, take $D$ greater than $2|h_0|$ plus the sum of the absolute values of all coefficients of $h$ plus 2. Now

$$
 Q(t)=-h(Dt)/h_0
$$

has integer coefficients, constant term $-1$, all other coefficients divisible by 4, and $Q(t)>1$ for $t\ge1$.

Use the simultaneous sieve of Section 8 on the roots of $Q$ modulo each prime through $Y$, excluding also its roots for the larger prime divisors of $wPB|h_0|$. There are at most $\deg f$ forbidden classes per prime and zero is allowed. The additional exclusions are available because the product is an element of $M$. A prime divisor $p\equiv3\bmod4$ of the resulting $Q(t)$ works. It avoids $P$ itself and gives the root $(A+Dt)/B$ modulo $p$. For any fixed positive standard $j$ we can use the sieve at $Y^j$ in place of $Y$, giving $p>Y^j$.

The lower bound is the purpose of the sieve here. For avoidance of just the prime divisors of $wPB|h_0|$ one could instead make $D$ a multiple of $4|h_0|wPB|h_0|$ and take $t=1$. The nonconstant terms of $Q(1)$ would then all vanish modulo $wPB|h_0|$. This elementary argument by itself gives no comparable lower bound.

### Compactness and the real closure

Ask for a prime as in (15) avoiding each individual nonzero integer of $M$. Introduce a residue representative for each element of $R$, impose its field diagram modulo $p$, and require that each integer of $M$ be represented by its own residue. All this is a type over the elementary diagram of $M$. To test a finite part, place its finitely many field elements in a finite extension of $K$ inside $R$. By the primitive element theorem this is $K(\theta)$ for some real algebraic $\theta$. In characteristic zero its minimal polynomial is separable. Clear its denominators to get $f$ as above. Write the finitely many elements as polynomials in $\theta$ with coefficients in $K$.

The required equalities are polynomial identities modulo the minimal polynomial. For each required inequality between two different elements, include the inverse of their difference and the corresponding identity. Collect the nonzero denominators, including those in the polynomial division identities and the leading coefficient of $f$, in the positive integer $w$ by multiplying their absolute values. Include also the finitely many integers the prime is required to avoid. This is just an externally finite product. The preceding construction, using the largest of the finitely many requested standard exponents $j$, supplies a good prime in $M$ and a root of $f$ modulo it. Evaluation at that root satisfies the finite diagram. Compactness proves (15).

Every positive element of $R$ is a nonzero square, and the negative of a nonzero square cannot be a square in the residue field by Section 9. This proves the claimed order test. It is an external statement about the embedded subfield. It does not assert that the entire residue field is ordered or that the image is definable in $M'$.

## 11. Checks and the outstanding issue

The companion script `idelta0-sieve-checks.py` reproduces two sets of finite checks with Python and SymPy.

* In 60 small instances with two non-base groups, even caps 2 and 4, and up to three forbidden residues, I checked the toggle, its inverse and its unpaired terms. The tests included a deliberately chosen common hit row. Across 961,250 marked records I checked both progression multiplicities against direct enumeration and the bound $4N$ for their difference. I also checked the band coefficient inequality at 400 sample parameter pairs.
* For 128 lists of one to four integers, including repeats and perfect squares, I constructed the signed-root polynomials by successive products of conjugates. I checked the sign and residue of 640 values of $F$. For 11,222 pairs of a polynomial and an odd prime below 500 avoiding its discriminant, the polynomial $G$ had all $2^r$ roots when the entries were squares and none otherwise.

These are checks of specific identities. The small test groups do not implement the asymptotic band decomposition, and numerical tests do not validate nonstandard induction.

The critical unresolved case can be expressed without residue fields. Suppose $P$ is a greatest prime, put $z=P$, take $s=1$, and forbid $-P$ modulo each prime. The explicit comparison (9) then gives the compression (10). What is missing is a proof in pure $I\Delta_0$ that this particular compression cannot exist, or a construction of a model satisfying the greatest-prime hypothesis. A proof for all bounded-definable compressions would be stronger than this route requires. Section 7 currently needs a power that is unavailable at $P$ under that hypothesis.

Neither the simultaneous cutoff nor the field embedding fills the gap. In (15), $Y^j<P$ for every standard $j$, and the type can require the new prime to avoid every individual nonzero element of the old model without requiring it to avoid itself. Replacing the elementary extension by the old model at this step would give a spurious contradiction.

## References

1. J. B. Paris, A. J. Wilkie and A. R. Woods, [Provability of the pigeonhole principle and the existence of infinitely many primes](https://www.cs.umd.edu/users/gasarch/TOPICS/provephp.pdf), *Journal of Symbolic Logic* 53 (1988), 1235–1244. See the diagonal argument and Theorems 9–11.
2. A. Atserias, [Improved bounds on the weak pigeonhole principle and infinitely many primes from weaker axioms](https://www.cs.upc.edu/~atserias/papers/primes/w072.pdf), [journal version](https://doi.org/10.1016/S0304-3975(02)00394-8). The relevant idea is the fixed-depth grouping of computations under a local power assumption.
3. J. Glivická and P. Glivický, [Shepherdson's theorems for fragments of open induction](https://arxiv.org/abs/1701.02001), for the integer-part characterization used in Section 10.
4. [Brun's (pure) sieve, Chapter 8](https://www.lolathompson.com/uploads/1/1/0/6/110629329/chapter_8_2024.pdf), for the classical truncation background. The formalization by the explicit comparisons above is the subject of this note.

