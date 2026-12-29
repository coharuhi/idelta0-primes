# A short substitute for the wide seed counter

The target remains unrestricted doubling for a free binary relation. This note describes a **conditional primitive derivation** and a mathematical proposal to discharge its remaining conditions. The separate six-layer experiment expands exact sums in the original derivation. It does not use this substitute.

The main certificate is `anchor_separate.lk`. Its statement is reconstructed by `audit.py` using the constructors of the unchanged checker. It has 6,922,109 ordinary inferences, 294 bounded inductions, 1,113,321 syntax declarations and three keep lists. All row counts are the same bounded formula. None of the proof instructions binds a new function symbol, performs a sum, or appeals to an outside rule.

## 1. What the certificate actually says

A rank frame is the four arithmetic conditions in `audit.space`. It allows an arithmetic tape of height $h$ at a dyadic radix. Use $x=2t$, $0<h$, $x≤h$, $q$ dyadic, $q≤h^{2048}$, $J≤h$, $x^{512}≤q$. The input also includes the short doubling list from 1 to $q^{33}$ in $J$ steps at the physical radix obtained by twenty squarings. These are hypotheses at the point of use. In the archived argument `proof/periods/plan175.py` derives the height and precision comparisons using $d=x^{256}$ and $c=d^2$. The new certificate starts at these comparisons.

Put
$$
 n=(q^{33})^{6·2^{20}},\quad c=x^{512},\quad j=\lfloor\log_2 n\rfloor,
 \quad H=h+2^{512}.
$$
Here $n$ denotes the seed domain, **not the hole count**. Only fixed powers occur as terms. The certificate constructs the corresponding doubling list of length $6·2^{20}J$ using the actual `permutations/seedlength` derivation and pays the domain bound using `summation/seedcost`. It proves existence of arithmetic parameters independently of the test. For any supplied correct list and parameters it derives the following conditional theorem. The arithmetic existence conjuncts make no reference to the oracle. This order matters when substituting a bounded formula with those parameters into the proof.

* One test index is free before generalization. For each index there are four local hypotheses, specified below. They imply the five interval laws for a canonical bounded graph. They also give the aligned graph, its indexed version on a doubling tape, the root characterization and the masked version.
* At indices 0, 1 and 2, the twelve local hypotheses imply all three sets of tree laws with a **common sibling**. The sibling is selected before the mask indices are supplied. The three roots are chosen before the masks as well. Each root satisfies its own unmasked full-interval graph.
* At the actual application the mask indices range over $[q^{32}]$ and $[q]$, and values over $[q^{256}+1]$. A node at height zero is $c$ or 0 according to its test on the masked seed. The local rounding bound is $|2w-u-v|≤2$. Out-of-range positions get zero. All three tables are total and single-valued.

The universal result does not say the local hypotheses hold for every oracle. It is the proof to use after specializing the oracle. In the full proof, making a different choice of a valid description separately at each occurrence would invalidate reuse of a root. The certificate instead minimizes on the bounded conjunction of validity and final discrepancy control. Unbounded quantifiers in its consequences never occur inside induction.

### Sizes with their witnesses

Write $L=\lfloor\log_2 H\rfloor$, $w=1152(L+1)$, $P=2^w$, $v$ a dyadic integer in $[w,2w]$, $p=2^v$ and $W=2p^2/P$. Also put
$$
 b=3(j+1)+2v+1,\quad A=2^b,\quad r=H^{514},\quad
 M=P^2·2p^2,\quad E=\lfloor M/r\rfloor.
$$
The certificates establish in arithmetic
$$
 (b+3)^2<H,\quad j(b+1)<H,\quad 2br^2<P,
 \quad cjE<M,\quad 0<M<H^{8192}.
$$
The small-domain WPHP used on $[2A]$ has an explicit size witness $X$ with binary log $H$. This differs from assuming WPHP at arbitrary size. The count used below has exactly $M$ bit positions. The numerical heights here serve the first design in the old proof. The shorter mathematical argument in the companion paper uses other parameters.

## 2. Four local hypotheses per test

Suppress the test index for now. There are row labels $u<N$, state codes $s<S$, and a bound on auxiliary table addresses. The main and companion rows at step $i$ and state $s$ are addressed by $4((iS+s)N+u)+1$ and the same number plus 2. A bit at time $t<M$ is stored at oracle coordinate $t+1$.

1. Some code is admissible at step zero.
2. Labels linked at step zero are equal.
3. At any admissible code at $i<j$, each proposed next coefficient string $a<2A$ leads to an admissible code at $i+1$. Every newly linked pair splits into two old linked pairs. For each member, the sum of its new main and companion bits equals the sum of the two indicated old main bits, at every position. Whenever a main and companion count differ by more than $E$, a bounded collection of matrix rows must satisfy the tests in Section 4.
4. Every admissible final code has the pointwise identities for units, joins and constant tests in Section 3. For each nontrivial join the two parent labels are linked in both orders.

The discrepancy bound at step $i$ is **derived**. The matrix calculation shows that for each excessive gap the coefficient string has a uniquely identifying tag below $A$. This tag can depend on the violation. If all $2A$ strings caused any violation, the relation of unique tags would be total without a collision. The primitive small-domain WPHP rules this out. Choose a string without a unique tag. All its new main and companion rows differ by at most $E$. The two old gap bounds and the two new errors imply the new bound $(i+1)E$ on linked main rows. Bounded induction gives a final state. Normalizing a count $m$ by $\lfloor cm/M\rfloor$ then gives the interval laws since $cjE<M$.

## 3. Cyclic translations and arbitrary interval widths

The primitive derivation `positions.lk` gives the arithmetic behind this realization. It uses 30,046 inferences, two bounded inductions and 9,508 syntax declarations. The standalone `cyclic.lk` and `widths.lk` give two earlier stages with 7,737 and 24,210 inferences. The independent targets are `audit.cyclic()`, `audit.widths()` and `audit.widths(True)`. These results have yet to be substituted into the oracle for the sampler.

Let $n=2^j$. The only dyadic property needed for the width argument is the actual predicate of the old proof. The number $n$ is positive, and any factor of $n$ greater than one is even. For each positive width $a$ let $D$ be the **largest common divisor** of $a,n$, and write $a=Dd$. There is such a $D$ by a bounded maximum search starting at 1. Its value and the quotient are unique.

If $2a≤n$, then $D≤a<n$ so $n/D$ is even. Thus $2D$ divides $n$ and $2a$. Conversely every common divisor of $2a,n$ above one is even. Its half divides $a$ and $n$, hence is at most $D$. This proves that doubling the width doubles the divisor and leaves $d$ unchanged. It avoids having to compute the binary valuation of the width.

Write
$$
 F_{l,a}(t)=R_0(l+d(t\bmod D)).
$$
The argument of $R_0$ lies in $[l,l+a)$. Units and constants therefore have their required values. The test is periodic modulo $n$. Given $r=t\bmod D$, the two residues of $t,t+D$ modulo $2D$ are $r,D+r$ in some order. Applying $R_0$ gives the pointwise identity
$$
 F_{l,2a}(t)+F_{l,2a}(t+D)=F_{l,a}(t)+F_{l+a,a}(t).
$$
The certificate proves both the permutation of the two truth values and the exact sum of any four digits representing them.

### Addresses and old links

Use the code
$$
 \operatorname{tag}(l,a,y,e)=2((ny+l)(n+1)+a)+e.
$$
Here $l<n$, $0<a≤n-l$, $y<n$ and $e<2$. The code is injective and less than $4n^3<N$. An even label has shift $y$. Its bit at sample $t$ is $F_{l,a}(t+y)$. For the companion used in an interval join reserve the odd label with $y=0$ and $D$ even, where $D$ now refers to that interval's own divisor. Its shift is $D/2$. This gives exactly the main and next labels in `localtree.py`. All unused labels have zero bits and may be left unlinked. Multiple labels can describe the same shift.

At stage zero only equal labels are linked. At stage $i>0$ link valid labels of the same interval whose shifts agree modulo $n/2^i$. At the end every pair for a join is therefore linked in both orders. If $j=0$ there is no nontrivial join.

At the step from $i$ to $i+1$ put $v=n/2^{i+1}$. For a label of shift $s$ with $r=s\bmod v$, the two old shifts $s,(s+v)\bmod n$ may be ordered as $u_0,u_1$ with
$$
 u_0\bmod 2v=r,\qquad u_1\bmod 2v=v+r.
$$
Use the even labels for these old shifts. For two newly linked labels the corresponding old labels are linked. At the first step, $2v=n$ makes the old shifts literally equal in each pair of corresponding positions. Only even old labels are used, so equality of their codes follows. The choice of $u_0,u_1$ is made **before** the universal quantifier over the tested sample. For every $t$, the two old bits then agree up to order with $F_{l,a}(t+s)$ and $F_{l,a}(t+s+v)$. This order of quantifiers and the residue facts are all in `positions.lk`.

### Proposed state and the remaining substitution

In the binary field $K$ take a nonzero binary coordinate functional $λ$. An admissible state at $i$ consists of $i$ consecutive blocks of $b+1$ bits, each a binary-coefficient polynomial of degree at most $b$. Thus $S=X$ suffices. For each $(z,u)∈K^2$ build a shift starting at zero, placing the bits $λ(uP_k(z))$ from **high to low**. Repeat each pair $2P^2$ times. When appending a polynomial the new shift is the old shift plus either zero or $v$. The companion uses the other choice. This produces the two bits just analyzed. The older note describes a separate XOR realization. Section 6 of the mathematical draft uses XOR for its single test, where no joining of arbitrary interval widths is necessary.

The primitive derivation handles the arithmetic statements on indices and truth values. There is still a formal step from these statements to a formula decoding every address and realizing all of the local sampler premises, with the state bits generated by field evaluation. The other main obligation is the matrix calculation below.

## 4. Proposed matrix rows for one excessive gap

Write $P_*$ for the proposed next polynomial and fix a violating label. Take the difference of the two old bits at that label in the order giving positive correlation with $h_{P_*}(z,u)=(-1)^{λ(uP_*(z))}$. The sign choice is a single bit. Denote the signed difference by $g(z,u)$. The gap divided by $M$ is exactly $\langle g,h_{P_*}\rangle$. It exceeds $1/r$ since the gap is an integer greater than $E$.

A tag contains a label, a sign, a coordinate $a<P$ and a field value. Use $3(j+1),1,v,v$ bits respectively. Accept a coefficient string at that tag if its polynomial agrees at $a$ with the named value and its signed correlation for the named label is at least $1/r$. Reject unused encodings. This relation at the current stage depends on the old state and the proposed string only. At each coordinate the true value gives an accepted tag. If there is a different string accepted there, choose the least such competitor $Q_a$. Otherwise use $P_*$ as a placeholder. All columns are defined regardless of the choice. The horizontal bound for index $a$ is only required when there is a competitor there.

Write $T=2p^2=PW$. Duplicate each sign-table coordinate. Replace $g=0$ by opposite signs on the two copies and a nonzero $g$ by two equal copies. Let $B_{at}$ be one exactly when $h_{Q_a}$ agrees with this completed predictor at $t<T$. Use the common domain $(a,k,t)∈[P]^2×[T]$ with $M$ positions. On it define
$$
 G(a,k,t)=B_{at},\qquad C(a,k,t)=[B_{at}=B_{kt}].
$$
The global rows are partitioned once by $a$ and once by $t$. A second partition of the first kind by $k$ gives the pairwise comparison counts. A second partition of the second kind by $a$ gives the counts over $k$. The other two kinds of rows have one designated position per bit. A row $H_a$ marks the $k$ where $Q_a(k)=P_*(k)$. A row $A_t$ marks the $a$ where $B_{at}=1$. Put each such mark in the first $P$ positions and zero elsewhere. For each partition, the even rows are all positions whose partition index is below the cut, intersected with the parent row. The odd rows are the individual bands. This realizes the three pointwise clauses of `stripes.divis` by disjoint union. The disjoint unions use the original positions throughout.

**Rows.** If the coordinate has a competitor, correlation gives $2r|G_a|≥(r+1)PT$. The polynomials $Q_a$ and $P_*$ are different, so $|H_a|≤b$. Distinct $Q_a,Q_k$ have at most $b$ common field coordinates. At each other coordinate, multiplication by the nonzero difference permutes the field, so exactly half the signs agree. Thus
$$
 2|C_{ak}|≤T+bW+T[Q_a(k)=P_*(k)].
$$
Here $2p≤W$ since $P≤p$. In the equal-polynomial case the indicator is one because $Q_k$ agrees with $P_*$ at $k$, including for the placeholder.

**Columns.** Fix $t$. Put $l=|A_t|$, $m=P-l$, $e=B_{at}$. Exactly $Pe$ entries of $G$ are set in the corresponding $k$-band. The number of entries of $C$ in that band is $l$ if $e=1$ and $m$ otherwise. Thus the two column bounds $|G_{ta}|≤Pe$ and $m+le≤|C_{ta}|+me$ hold with equality. The LK proof takes these bounds, partition identities and the conditional row bounds as inputs. It proves the square inequality and its summation. If every tag of the proposed kind has a competitor, the resulting inequality $P≤2br^2$ contradicts the proved parameter bound.

**Address allocation.** The state-validity and link flags have second coordinate zero and use different parities. The acceptance flags have even first coordinate below $4jSA$ and second coordinate below $A+1$. The ordinary and companion count bits have odd first coordinate and second coordinate in $[1,M]$. Use second coordinate $M+A+1$ for the input test. These ranges leave the matrix rows free above $4(j+1)S(N+A)+4$. Allocate one group per old step, old state, proposed string and offending label, using their mixed-radix tuple as index. Within the group allocate thirteen disjoint consecutive blocks of length $(2M+1)^2$. This dominates all required offsets, including $i(2P+1)+2P$ for $i<T$. A fixed arithmetic term therefore bounds the entire address range. In the three-test certificate replace each first coordinate $z$ by $4z+i$ for test $i=0,1,2$. Mask queries use residue 3 with a paired first coordinate. These are disjoint formula cases. No string representing the collection of tables has to exist.

## 5. What remains

The last two sections specify how to replace each query with an arithmetic formula referring to the original input. The missing primitive work includes field evaluation from coefficient strings, the root bound, agreement counts, the address definitions and their composition with the local interval identities. That substitution must be made capture-free in the actual proof. The result still has to be connected through the concrete prefix tests to the rest of the unrestricted argument. The new certificates do not remove a wide instruction from the old replay on their own.

The shared positions explain why arbitrary syntactic predicate substitution is expensive. Substituting separately inside 8,192 nested count layers can force a traversal of every level. The three-test proof first closes the raw counter with an explicit argument for its row number. The tag is supplied as part of this argument, so the raw counter body is independent of it. This is ordinary first-order quantification and substitution.

## 6. Replays and variants

| Target | Inferences | Bounded inductions | Scope |
|---|---:|---:|---|
| `anchor_room` | 1,032,501 | 39 | Size inequalities |
| `anchor_parameters` | 1,383,721 | 60 | Existence of all parameters |
| `anchor_tree` | 6,152,300 | 138 | Canonical interval graph under four local hypotheses |
| `anchor_caller` | 6,407,420 | 207 | Aligned blocks, indexed tree, root value |
| `anchor_trio` | 6,612,325 | 262 | Three masked tests and one common sibling |
| `anchor_paid` | 6,922,606 | 294 | Application to the original clock and precision |
| `anchor_separate` | 6,922,109 | 294 | Arithmetic witnesses precede the uniform implication |

These counts are alternatives. Adding them would count the same work several times. The final variant contains the proof construction of the preceding stages. Its universal conditional form is preferable when instantiating the oracle.
