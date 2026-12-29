# The wide averages needed for WPHP

The wide calls in the upstream proof supply local rules for an interval average. A direct exact sum with a layer for each factor of $h$ would require $2^{42}$ layers. Here is a different construction aimed at those local rules. It uses a single product of short lists for all intervals, so that one exact identity suffices at a join.

**Status.** The following certificates are literal primitive derivations, each checked against an independently reconstructed statement. They have overlapping dependencies. The mathematical substitutions in §§4–6 below are still to be written in LK. No wide call has been removed from the unrestricted derivation.

| File | Inferences | Inductions | What the conclusion supplies |
|---|---:|---:|---|
| `frame_sample.lk` | 1,755,619 | 150 | One simultaneous binary selection for a general matrix of integer pairs |
| `frame_walk.lk` | 1,766,836 | 152 | Repeated selection under local identities for the preceding and succeeding states |
| `decay.lk` | 757,122 | 39 | Numerical loss and product length at the required constants |
| `jump.lk` | 13,311 | 1 | Composition of 65,536 contraction implications |
| `product.lk` | 2,565,648 | 192 | Success of the whole iteration under explicit local conditions |
| `lifts.lk` | 4,995 | 1 | Residues of the two parent translates and the exact sum of their source bits |
| `interval.lk` | 16,738,882 | 51 | An actual short prefix graph and all interval laws under four sample conditions |

Each occurrence of a graph inside these proofs is expanded to the language of arithmetic with one free binary relation. The notation in this note abbreviates formulas. The functions in `audit.py` specify the exact syntax, including the coding of unrelated predicates into a single binary relation.

## 1. Parameters

Write $[n]=\{0,\ldots,n-1\}$, $L(n)=\lfloor\log_2 n\rfloor$ for $n>0$. The input frame has $h<b$, $B=b+1$, $B$ dyadic and a witness $z\le U$ of rank $h$. Rank means that $z$ is dyadic and there are $w,t\le z$ with $z+w=1+Bw$ and $w=bt+h$. In the actual upstream use, $h>0$ and the sizes satisfy
$$
 1\le n\le h^{2^{42}},\qquad 0\le c\le h^{512}.
$$
The second bound costs a change to the intermediate interfaces. The final choice in `proof/periods/plan175.py` is $(2t)^{512}$ with $2t\le h$.

Use $H=h+2^{512}$. The frame proof obtains a binary space parameter $X<2U\,2^{2^{512}}$ with $L(X)=H$. It uses the spacing of successive addresses to derive $L(U)\ge h$ and forms the additional fixed term by 512 squarings. The selection theorem chooses $r=u+1$ with
$$
 2^{64}\le r,\qquad r^8\le H\le r^{16}.
$$
The constants used for selection and the final product are
$$
 m=2r^3,\quad K=2^{16},\quad M=m^K,\quad
 j=L(n),\quad C=H^{2^{46}}.
$$
$C$ is an upper bound on the number of rows, widths and the exclusive bound on entries. The joint proof uses $C$ itself as the row count and value bound and gives zero values to unused rows in the intended application.

**Numerical lemma.** If $n\le H^{2^{42}}$ and $c\le H^{512}$, then
$$
 c(2j)^K<r^K,\qquad M\le H^{32768}.
$$

Put $k=L(r)\ge64$, $\ell=L(k+1)$. The product inequalities for binary logarithms give $j\le 2^{46}(k+1)$. Put $q=\lfloor k/16\rfloor$. Then $k+1\le16(q+1)$ so $\ell\le q+4$. Hence $8(\ell+48)\le7k$ by $16q\le k$ and $k\ge64$. The bit length of $(2^{47}(k+1))^8$ is at most $8(\ell+48)$, whereas the floor logarithm of $r^7$ is at least $7k$. Consequently $(2j)^8<r^7$. Raise this to power $8192$ and use $c\le r^{8192}$. The second bound follows from $m\le r^4$ and $r^8\le H$. These are the integer comparisons in `decay.lk`. No rational powers in this argument are needed.

## 2. Selecting one word for all rows

Suppose $1\le T,W,V\le C$. For each of $T$ rows there are $m$ pairs $a_i,b_i<V$, each of width $|a_i-b_i|\le W$. No constraint is imposed on the differences between different rows. In the first certificate the pair relation for row $t$ is
$$
 R\big(t,(iV+a_i)V+b_i\big).
$$
A row is valid if the pair exists uniquely at each position and satisfies the width condition. One common word of $m$ bits simultaneously works for all valid rows. A one selects $a_i$, a zero selects $b_i$. Let $P$ denote the total of both columns and $S$ the selected total. The exact conclusion, expressed by two histories of prefix values, is
$$
       |2rS-rP|\le 2mW .
$$

Thus the new mean differs from the paired mean by at most $W/r$. The input supports arbitrarily many invalid rows because the estimate is conditional on validity row by row. The repeated-selection version below just asks for valid rows throughout a local step.

[Prediction.md](Prediction.md) proves the binary selection estimate using an integer-valued quadratic weight and a small-domain diagonal argument. [Thinning.md](Thinning.md) explains the conversion to columns of integer payoffs. The proof consumes no prior summation predicate. It stores the totals by literal prefix tapes within the available clock space.

## 3. What the repeated-selection proof actually assumes

Here is the local implication used in `walk.lk`. There is a state bound $B_*$ and a value bound $D_*$. At level $i$ there is an admissibility predicate on states $p<B_*$ and a relation $D_i(p,a,b)$ on ordered pairs of values below $D_*$. An ordered pair describes a difference whose upper bound we care about. It need not describe all pairs of values.

* Initially some admissible state has $a\le b$ on every declared difference.
* From each admissible state at $i<j$ one supplies a valid matrix of pairs as in §2. For **each** binary word there must exist an admissible next state. For any declared difference $(a,b)$ there, two rows of the preceding matrix must have the following property for the supplied word.
* Whenever their two total histories have results $(P,S)$ and $(Q,V')$, the selected totals are $a=S$ and $b=V'$. There are earlier differences $(d_0,e_0)$ and $(d_1,e_1)$ with $P=d_0+d_1$ and $Q=e_0+e_1$.

The hypothesis about every word is structural. It asks for no good word. If the preceding differences satisfy $r(d-e)\le 2imW$, the good word of §2 gives
$$
 2r(a-b)\le r(P-Q)+4mW\le 4(i+1)mW.
$$
Bounded induction on $i$ now gives an admissible final state with $r(a-b)\le 2jmW$ for every declared difference. Only one state is required at each induction step. The histories giving the totals are actually obtained by the selection proof.

The outer relation $G(i,w)$ describes success after $i$ factors with integer oscillation at most $w<C$. The protocol in `product.lk` assumes $G(0,1)$, preservation of width zero, and the preceding local data whenever $G(i,w)$ with $0<w<C$ and $i<K$. At the end of such a walk, some $v<C$ must satisfy $G(i+1,v)$, with $v=0$ or a declared difference $a=b+v$. This last clause makes the new bound available by taking the maximum. All these conditions are ordinary formulas about one relation, with a different tag for each factor and width. They are quantified over the tape representations produced by the proof. In particular no construction of the matrix may inspect the word before fixing its entries.

The conclusion of the step is
$$
 G(i,w)\implies \exists v<C\,\big(G(i+1,v)\land rv\le(2jm)w\big).
$$
Composing an implication of length $d$ twice squares its two coefficients. Sixteen such compositions and the numerical lemma give
$$
            \exists v<C\,\big(G(K,v)\land cv<M\big).
$$
The final theorem proves $M\le H^{32768}$ even outside the protocol implication, for the indicated sizes. It does not assert that every relation satisfies the protocol.

## 4. Proposed concrete realization by translations

The following is the mathematical instantiation still needed in the proof writer.

Take the cyclic group $A=\mathbb Z/2^j\mathbb Z$. For every nonempty $[l,l+a)\subseteq[n]$, write $a=dD$ with $d$ odd and $D$ dyadic. Define
$$
 f_{l,a}(x)=P\big(l+d(x\bmod D)\big).
$$
Here $P$ is the actual seed test. Since $D\le2^j$, $D$ divides the group order. On non-dyadic intervals the function reads a single progression. The required local rules make no assertion about the true density there.

A product sample of $i$ lists $S^{(0)},\ldots,S^{(i-1)}$, each of $m$ shifts, defines for every test the integer function
$$
 F_{i,l,a}(x)=\sum_{e<m^i} f_{l,a}\left(x+\sum_{q<i}S^{(q)}_{\operatorname{digit}_q(e)}\right).
$$
Digits here are in base $m$, the inner addition is in $A$, and multiplicities are retained. The empty sample has just one term. Let $G(i,w)$ mean that there is such a code with every function having oscillation at most $w$ on $A$. Take the least successful code for fixed $i,w$ when forming the matrix. At $w=0$ any next list preserves constancy.

For $w>0$ a state of the inner walk is an $m$-tuple $S$ of shifts. For a test and point $x$ its value is
$$
             V_S(x)=\sum_{t<m} F_{i,l,a}(x+S_t).
$$
Declare both directions of all differences of these values for a fixed test and points in the same coset of the subgroup of order $2^k$ at level $k$. At level zero all differences vanish. At $k<j$ put $z=2^{j-k-1}$. In row $(l,a,x)$ the two entries at position $t$ are
$$
 F_{i,l,a}(x+S_t),\qquad F_{i,l,a}(x+S_t+z).
$$
Their difference has magnitude at most $w$. The chosen side replaces $S_t$ by $S_t$ or $S_t+z$ for **every** row. The two-row identity of §3 follows by matching $(x,x+z)$ with $(y,y+z)$ in the smaller cosets. If $x,y$ lie in different smaller cosets, reverse one pair. This needs no global count over the group. The number of rows is at most $n^3<C$. Entries are at most $m^i\le M<C$. A common absolute bound for the old and new differences can be taken larger than $M$.

At the end of the walk append $S$ as the new highest base-$m$ digit. Block decomposition gives $V_S(x)=F_{i+1,l,a}(x)$. The largest positive declared difference, or zero if none, supplies the required $v$. The step will need a literal induction comparing the concatenated prefix to the two histories. This is one of the missing proofs.

For storage it suffices to keep the $K$ lists, not all $M$ tuples. The lists require at most $Km(j+1)$ bits. The logarithm bound in §1 gives $j+1\le2^{46}(k+1)$ using the bit length upper bound, and $k+1\le r$. Thus $Km(j+1)\le 2^{63}r^4\le H$. The list code, a fixed number of comparable records and short traces fit in fixed powers of the enlarged frame bound. A constant number of powers of the fixed padding term can also be used. Prefixes of the required powers of $m$ up through $K$ can be coded with a fixed number of bounded entries, each at most $M$. The proposed bounded graph uses one variable product index, not a nesting of 65,536 definitions. The coding and the bounds on the concrete digit operations have not all been compiled.

## 5. From flatness to the actual interval interface

The primitive theorem in `interval.lk` starts with just the original four frame assumptions and $M\le H^{32768}$. It supplies the full prefix laws for arbitrary bit rows of this length. The row with number $t$ has bit $R(t,e+1)$ at $e<M$. The source predicate uses $R(x,0)$. For interval $[l,l+a)$ the main row is $t=2(l(n+1)+a)$ and the companion is $t+1$.

The proof physically constructs a suitable larger radix and address space. Squaring both 25 times gives $B'=B^{2^{25}}$ and $U'=U^{2^{25}}$, retaining the height $h$. The first ten squarings make the radix larger than $H+1$, the remaining fifteen make it larger than $H^{32768}$. For a fixed $B'$ the rank witnesses at indices $i,j$ multiply to a witness at $i+j$. Indeed if $x=1+b'w$ and $y=1+b't$ then the new auxiliary witness is $w+t+b'wt$. From rank one, 512 squarings supply the fixed extra height $2^{512}$. The enlarged address bound is $U'(B')^{2^{512}}$. No total variable exponential is used.

For $M>0$ the interval conclusion assumes the following facts.

* A unit main row is the corresponding source bit at every sample position.
* At a legal join, the sum of the two parent bits equals the sum of the two child main bits at every sample position. The parent totals $p,p'$ satisfy $c|p-p'|<M$. The statement uses two strict integer inequalities.
* An entirely false test gives an entirely false main row at the root.
* An entirely true test gives an entirely true main row at the root.

The main-row count $p$ determines the rate $v=\lfloor cp/M\rfloor$ on a legal interval. The primitive proof derives availability in $[0,c]$, uniqueness, the unit rule, both constant-root rules and the join error. To see the last step, let $d,e$ be the child counts. Induction on the sample prefix gives $p+p'=d+e$. Thus $|2cp-cd-ce|<M$. Taking floors changes either side of the normalized comparison by less than two. The integer difference has magnitude below three, hence at most two.

For the intended product sample use the main row at translate 0. For the parent of length $2a$ with $a=dD$, take its companion at translate $D$. For any $z$ the residues of $z,z+D$ modulo $2D$ are the two lifts of one residue modulo $D$. Therefore
$$
 f_{l,2a}(z)+f_{l,2a}(z+D)=f_{l,a}(z)+f_{l+a,a}(z).
$$
The common product sample makes this an identity at each position. The local calculation is now checked in `lifts.lk`. Given the divisions of $z$ by $D$ and $2D$ and of $z+D$ by $2D$, it divides the first quotient by two, proves the two possible permutations of the residues, then proves the same permutation of the addresses and equality of the two bit sums for free $R$. The product-index and shift substitutions remain to be made. The final error bound supplies the strict inequality on the parent totals. Constant and unit claims follow from the address bounds. These facts must be derived after substituting the actual test. The two universal results use their binary predicate slots for different purposes. They cannot be applied to the same uninterpreted relation and then connected by a cut alone.

## 6. Remaining integration

The intended splice points are `proof/summation/rootavg.py` and `proof/passes/fixedrate.py`. They must return the identical rate graph to `proof/alignment/aligned.py` and `proof/passes/valued.py`. Recovering the test by matching the old graph in `proof/library/readroot.py` also has to change. The upstream intermediate lemmas pass a more general precision parameter. Thread $c\le H^{512}$ back to the place where $2t\le h$ is proved. Then regenerate the arithmetic counts, reclassify their weights, expand every remaining short instance, and replay the prescribed free-relation goal.

The main unfinished mathematical formalization is to provide the concrete product-list relation in §4 and derive its local obligations in the object calculus. The finite tests in `check_math.py` exercise some of these identities and are separate from the primitive proofs.
