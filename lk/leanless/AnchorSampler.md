# A single short sample from the decoder's own code

This replaces §§2–4 (betting, thinning and product lists) of [OneGenerator.md](OneGenerator.md). The substitution is mathematical. The full construction has not yet been compiled to primitive LK. The coding argument below uses the same polynomial agreement bound and the same advice obstruction as the outer generator.

## 1. Isolation at one coordinate

Let $p$ be a power of two, $K$ the binary field of size $p$, and $\lambda$ a fixed nonzero binary coordinate functional. For a polynomial $P$ of degree at most $d$ put
$$
     h_P(x,u)=(-1)^{\lambda(uP(x))},\qquad x,u\in K .
$$
The mean inner product of two different such sign tables is at most $d/p$. At a point of disagreement the sum over $u$ vanishes by a translation. There are at most $d$ points of agreement.

Fix a table $g$ on $K^2$ with values in $[-1,1]$ on a common rational grid. Call $P$ good if $\langle g,h_P\rangle\ge\eta>0$. Suppose $2d<p\eta^2$. **Each good polynomial has a coordinate $z$ at which its value determines it uniquely among the good polynomials.**

Indeed suppose a good $P$ has no such coordinate. For every $z$ choose the least good $Q_z\ne P$ satisfying $Q_z(z)=P(z)$. Each fixed $Q$ occurs at most $d$ times. Put $V=\operatorname{av}_z h_{Q_z}$. Then
$$
 \eta^2 \le \langle g,V\rangle^2\le\langle V,V\rangle
 =\operatorname{av}_{z,z'}\langle h_{Q_z},h_{Q_{z'}}\rangle
 \le d/p + d/p.
$$
The first $d/p$ is an upper bound on the fraction of equal polynomials, obtained by fixing $z$ and varying $z'$. The second bounds all other contributions. This is a contradiction. All sums here have only field variables as indices. No list of good polynomial codes is constructed or counted.

For the version with one coordinate excluded, replace $p$ in both denominators by $p-1$. More generally, if $a>0$ coordinates have a competitor then $\eta^2\le d/a+d/(p-1)$ by averaging over just those coordinates. An indicator and the positive integer $a$ suffice for this restriction. This is exactly the estimate used for the anchor in the outer decoder.

## 2. A sign table beating a short family

Write $H$ for an available bit length. Let $t\le H^{1/32}$ and take $H\le q<4H$ a power of four. Use the same field as in the outer decoder, with $p=2^v$, $q^{120}\le p<q^{240}$, and set $\eta=q^{-50}$. Take
$$
           b=t+2v+1,\qquad d=b(b+1)-1 .
$$
In particular $2d<p\eta^2$ for all sufficiently large $H$. A message is a sequence of $b+1$ words of $b$ bits. Use the individual bits as the successive coefficients of a polynomial over $K$, allowing leading zeros. These polynomials all fit as actual numbers. Their binary coefficient vectors take $b(b+1)$ bits. Even the more generous bound $O(vb^2)$ fits in $O(H)$ bits.

Given any boundedly specified family $g_y:K^2\longrightarrow\{-1,0,1\}$ for $y<2^t$, there is such a $P$ with
$$
                |\langle g_y,h_P\rangle|<\eta\qquad\text{for every }y .
$$
An advice word of length $b$ can store $y$, one sign, $z$ and $P(z)$. From this advice, search for a unique message polynomial with the prescribed value at $z$ and score at least $\eta$ against the signed table. Output any requested message word, using zero as default if the search is unsuccessful or ambiguous. This is a total bounded decoder. Every violating message is a row of this decoder by §1. The missed-update lemma supplies a message which is not a row. This particular message works.

Equivalently one can take a message of only $b+1$ **bits** and use the small-domain WPHP for $2^{b+1}$ inputs and $2^b$ advice strings. The larger-message version reuses the same update lemma in both parts of the proof.

## 3. Flattening in one list

For a test $F$ of $t$ bits, begin at $S(x,u)=0^t$. At step $j<t$ form the $2^t$ tables
$$
 g_y(x,u)= F(y\oplus S(x,u))-F(y\oplus S(x,u)\oplus e_j).
$$
Use §2 and insert $\lambda(uP_j(x))$ in bit $j$ of $S$. The lower bits are left unchanged and the higher bits are still zero. If $A_j(y)$ is the fraction of successes on the list after $j$ steps, then
$$
 2A_{j+1}(y)-A_j(y)-A_j(y\oplus e_j)=\langle g_y,h_{P_j}\rangle .
$$
Thus the change from the exact two-point average is less than $\eta/2$. By induction, for inputs differing only in the first $j$ bits the scores differ by at most $j\eta$. For the step match the two old pairs so that their $j$th bits agree. The two half-sums differ by at most $j\eta$ and the two errors cost at most $\eta$ together. At the end,
$$
            |A_t(y)-A_t(y')|\le t\eta\le q^{-49}.
$$

There are exactly $p^2$ shifts, with repetitions allowed. The description consists of **only $t$ coefficient vectors**, using $O(tb^2)$ bits. At any step one can reconstruct each previous bit of any shift by a polynomial evaluation. One never stores the list of $p^2$ shifts. The step uses the previous vectors as parameters throughout the decoder construction. The new polynomial does not enter the definition of its own test family. Existence of the whole description follows by bounded induction on $j$. For a uniform score formula one can choose the least complete description satisfying the final flatness test.

## 4. Inserting the score into the outer proof

Use $A_t(0)$ for the score at each prefix test. A constant test gets its exact value. In the three-score argument of [OneGenerator.md](OneGenerator.md) all three lists have length $p^2$ and the mask has $p^4$ possibilities. The common table has
$$
                           T=(p^2)^3 p^4=p^{10}
$$
columns. The test-specific partitions have $p^8$ bands of size $p^2$, and the fixing partition has $p^6$ bands of size $p^4$. Thus $T<q^{2400}$. For $h=\lfloor H^{1/2}\rfloor$ and sufficiently large $H$ this fits the counter length $(h+2^{512})^{8192}$ in the primitive stripes proof.

Use the parent twice on the positive side and the two children on the negative side, or interchange signs. Put $E=\lceil p^2/q^{49}\rceil$, $D=\lfloor p^4/q^{44}\rfloor$. A discrepancy greater than $q^{-44}$ in the scores of the parent and the two-child mean implies that the signed difference of the four counts exceeds $2p^2/q^{44}$. Since $4E<p^2/q^{44}$ for large $q$, the gap condition of the stripes lemma follows after multiplying by $p^8$. Its conclusion gives a mask band whose signed count is greater than $D$. Division by $p^4$ gives predictor correlation greater than $q^{-44}$. The decoder of §5 there is unchanged.

## 5. The old interval interface

The same construction works for a family of tests simultaneously. Add the family index to $y$ in the advice and keep the sign, anchor and value. For the seed interval application take $j=\lfloor\log_2 n\rfloor$, $n\le H^{2^{42}}$. Let the family consist of one test for each nonempty subinterval $[l,l+a)$ of $[n]$. Write $a=dD$ with $d$ odd and $D$ dyadic. On $j$-bit words put
$$
                    F_{l,a}(x)=P(l+d(x\bmod D)).
$$
The same list is used for every interval and every translate. The group operation is XOR. When $2a$ is legal, switching bit $\log_2 D$ of a word interchanges the two lifts of its residue modulo $D$ to residues modulo $2D$. Thus the two parent reads at $x,x\oplus D$ have exactly the sum of the two child reads at $x$. This is a pointwise fact for every sample column.

Here the precision is $c\le H^{512}$. Use $\eta=H^{-516}$ and choose $v$ a power of two between $1100\log_2 H$ and $2200\log_2 H$. Use $b=3(j+1)+2v+1$ to hold two endpoints, a translate, sign, coordinate and value. Then $2b(b+1)<p\eta^2$ and $cj\eta<1$ for sufficiently large $H$. The list length $p^2\le H^{4400}$ fits even a depth-13 short counter. Its description costs $O(jb^2)$ bits, a fixed multiple of $(\log H)^3$, which is eventually below $H$. No number with $n$ bits occurs.

These asymptotic comparisons alone do not certify every value of the original frame. For a literal replacement use explicit padding bounds and prove them with the numerical rules. The original seed interface also has to receive its precision bound from the caller. The primitive certificate for the interval laws checks its stated assumptions. It does not construct these particular polynomials or the field.
