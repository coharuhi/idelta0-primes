# Depth and error bounds in the proposed proof

Supplement to *A proposed proof of unbounded primes in bounded induction*  
12 December 2026

**Scope.** Part I checks compatibility with a known Frege lower bound. Part II gives a more explicit version of the walk induction in §§7–8 of the draft, conditional on its averaging trees and short computations. Both parts address possible failures of the argument. Neither constitutes independent verification of the full theorem.

## I. Why the proof depth depends on the accuracy

### 1. What the Frege lower bound requires

Use $a$ for the exponent in the draft's proposed upper bound $m\le(1+H^{-a})b$, where $H=\lfloor\log_2 X\rfloor$. Use $c$ for the exponent of the surplus in the propositional pigeonhole principle, and $r$ for the proof-size exponent in [1].

For the translation one needs induction with an extra predicate $R$. The draft appears to extend to $I\Delta_0(R)$, taking $R$ as a relation on pairs. Each occurrence of the proposed injection in §10 is a bounded test on its graph. In the rest of the proof the estimators, decoders and short computations accept fixed predicates. In this reading their induction formulas may all contain $R$. No code for its graph is supplied. Under this extension, the Paris–Wilkie translation [2, Theorem 10.2.2] applies to the bounded implication from the numerical conditions to failure of injectivity. The depth constant may depend on the entire arithmetic proof.

Take $b=X=n$ and $C=2$. There is a small endpoint issue. The conclusion of (A) permits equality. For $m=n+\lfloor n/(\log_2 n)^c\rfloor$ take **$a=c+1$**. For large $n$ the surplus is then strictly larger than $n/H^a$. One can equivalently specialize the arithmetic implication to numerical $n,m$, with the numerical tests evaluated in the translation. A unary oracle can encode pairs by a polynomial pairing. For the usual relational version take the least hole in a nonempty row. This adds only constant depth.

Use the sufficient range $c>8^h(r+3)$ in §5 of Buresh-Oppenheim, Beame, Pitassi, Raz and Sabharwal [1]. The lower bound covers the functional and onto version as well. Taking $r=2$ already beats every fixed polynomial in $n$. Thus if the relativized argument gives polynomial-size proofs, their depths, with the convention of [1] and any fixed conversion overhead included, must satisfy
$$
                       h(c+1)\ \ge\ \log_8(c/5).
$$
The limit in proof size is taken with $c$ fixed. The lower bound does not require the degree of the polynomial upper bound to be uniform in $c$.

### 2. A stronger obstruction for the estimator itself

Here we work in **ordinary finite mathematics**. This check is independent of whether the construction is formalizable in bounded induction. It applies to any correct oracle estimator with the stated interface.

Suppose the graph of the root value of (9) is computed on arbitrary input predicates by unbounded fan-in AND/OR circuits with input literals, size $X^{O_d(1)}$, and depth at most $q(d)$ uniformly over the candidate output values. Fix integer $d\ge 2$. The numerical parameters and the candidate rational value can be hardwired. Use a canonical representation with polynomially many possibilities in $H$, as in §6. Set
$$
       X=2^H,\qquad t=\lfloor(d-1/2)\log_2 H\rfloor,\qquad N=2^t.
$$
For arbitrary bits $z_0,\ldots,z_{N-1}$, use them as the indicator of a subset of the $t$-cube. If the root is $p$, induction in the ordinary binary tree gives
$$
 \left|Np-\sum_{i<N}z_i\right|\le NtH^{-d}
                         \le \frac{t}{\sqrt H}<\frac12 .
$$
Thus the OR over all candidate values $p$ for which the nearest integer to $Np$ is odd computes parity. This final OR adds at most one layer. It is an OR over hardwired alternatives, so threshold gates or arithmetic gates are unnecessary.

The sharp parity lower bound [3,4] requires size $\exp(\Omega_q(N^{1/q}))$ at depth $q+1$ for fixed $q\ge1$. If $q\le d-1$, then
$$
     N^{1/q}=\Omega_d\!\left(H^{(d-1/2)/q}\right)=\omega(H),
     \qquad X^{O_d(1)}=2^{O_d(H)}.
$$
This is impossible. Hence **$q(d)\ge d$** in this convention. The same proof works with leaf error $O(H^{-d})$ and local error $O(H^{-d})$.

For bounded formulas of quantifier rank $s$ with all numerical inputs bounded by $X^{O_d(1)}$, the circuit depth is at most $2s+O(1)$. Put the Boolean part of each existential body in DNF, treating deeper quantified subformulas as atoms. The outer OR merges with the existential. Use CNF for universals. This costs at most two layers per quantifier, with formula-dependent constants in the size. Thus the rank is $\Omega(d)$.

### 3. Where the growing depth actually occurs

In the draft $P_0=10(a+10)+50$. Section 8 chooses $D>10K+P_0+50$, and §7 asks for (9) at least this accurate, with a further precision margin. This makes the parity test relevant. There is also a direct syntactic explanation. The first design has $w\ge 40(d+5)L$ with $L=\lceil\log_2 H\rceil$, and uses $t_1=wQ$ seed bits with $Q=2^{8(K_1+2)}$, $K_1 L\ge w$. Its exact seed sum has $2^{wQ}$ terms. In the literal §1.1 implementation the inner one-bit counts use a state with $O_d(L)$ bits. Taking $\beta=1/2$ gives blocks of length $\lfloor H^{1/4}\rfloor$. To reach $2^{wQ}$ iterations by repeated blocking one needs at least $4wQ/\log_2 H$ levels, up to integer rounding. Each level checks a boundary record by an existential quantifier followed by a universal block check. This number of levels is standard for each $d$, but grows rapidly with $d$.

The parity check can even be put inside the unguarded bucket-density formula of §9 at fixed pigeonhole parameters. In ordinary finite mathematics the projected shifts span the first $t$ output bits. Indeed the starting walk has parity bias strictly between $-1$ and $1$ for every nonzero parity. If the current bias is $u$, the next absolute bias is at most $u^2+4^{-l}(1-u^2)<1$ by the small label graph bound applied to the parity of the shift. A missing direction would have bias one. Choose $t$ labels whose projections are a basis. For a domain containing $[X]$ use $t$ low input blocks, each taking just the field values zero and one. They fit below $X$ since $t\cdot O(L)=O_d(L^2)<H$. The corresponding $N$ inputs map bijectively to the $t$-cube with those labels. Hardwire the remaining labels.

On these inputs let the graph give value zero or one according to an independent bit, and give value one elsewhere. Then the hash image of $V_{0,1}$ in §10 has arbitrary membership bits up to a fixed permutation. This tests the estimator on a total but noninjective graph. It is defined on arbitrary predicates, and no satisfying assignment to the pigeonhole instance is needed.

**Scope of the bound.** Linear depth is necessary for the estimator. A different proof or translation may omit it. The draft makes no optimized depth claim after cut elimination.

## II. A direct check of the induction on walks

### 4. Rules for comparing formulas

Work now in a model of $I\Delta_0$ with $H$ infinite, allowing the oracle just discussed if induction is extended accordingly. Assume the short operations of §1, the averaging trees of (9) at each fixed precision, and the short label graphs of §8.2. The graph hypothesis is examined separately in Part II, item 9. The aim is to derive (13) with a single bounded induction in the stage variable and explicit error bounds.

Let $M(F)$ denote the §7 tree root over the indicated input bits. For functions of absolute value at most four use a fixed grid of mesh at most $\zeta=H^{-D}$ for the trees, with input values on any common rational grid of polynomial denominator. Choose the underlying indicator precision sufficiently high. For example, on $[-4,4]$ with input denominator $Q'$ write $F$ as $-4$ plus $1/Q'$ times the sum of the $8Q'$ positive-level indicators for $F+4$. Average the indicator trees this way and round nodes to a common dyadic grid. With indicator error at most $H^{-D-2}$ the leaf error is at most $\zeta$ and the one-step error is at most $3\zeta$. For tests of absolute value at most one, use the threshold expansion on $[-1,1]$ itself and round to a grid including its endpoints. This keeps all nodes in the interval.

Take $B=H^2$ and $\rho=(1+6B)\zeta$. All cubes here have length at most $B$ and in fact length $O(H)$ for fixed construction constants. The larger numerical bound is used solely in the error allowance. No string of length $B$ is required.

**Comparison rule.** If $\sum_i w_i F_i(x)\le b$ pointwise, then
$$
                    \sum_i w_i M(F_i)\le b+\rho\sum_i |w_i|. \tag{S1}
$$
This includes signed weights and an exact short average over one index. We require uniform formulas over the short indices, with common denominators for each family and weights independent of $x$. One may translate the argument in any summand by its own fixed XOR mask without changing its root. To prove this, at each level translate the suffix in the formula for that summand. The two children can exchange places. The comparison costs $\zeta\sum|w_i|$ at the leaves and at most $3\zeta\sum|w_i|$ per level by bounded induction. The sum over $i$ is taken separately at each queried node by §1. Several fixed families use a fixed product of their common denominators.

One may also insert unused positions, keeping the order of the used bits. At any level evaluate the old tree at the number of used positions already freed and the remaining used suffix. At a dummy position its two children agree exactly. Thus (S1) covers such comparisons with the same allowance.

Two consequences will be used. If a function is estimated on a prefix of bits for each fixed suffix and then exactly averaged over a short suffix, its estimate differs from the joint estimate by at most $2\rho$. Compare the lower trees at the interface by (S1) with their shorter actual length, then propagate the bound over the suffix, using the exact suffix tree. More precisely the bound is at most $(2+6n_1+3n_2)\zeta$ for lengths $n_1,n_2$. Also
$$
                 |M_{x,y}(f(x)f(y))-M(f)^2|\le 4\rho \tag{S2}
$$
for $|f|\le1$. For each $y$ compare the lower $x$ tree to the tree for $f$ multiplied by $f(y)$. Compare the remaining levels to the $y$ tree multiplied by $M(f)$, allowing one more leaf rounding. These proofs use at most two successive comparisons of fixed formulas. No independence axiom is being assumed for $M$.

### 5. Exact label sums and the initial bound

From here on, every average over one walk's labels, a pair of labels or a coupling path is an **exact** short average, denoted by $\operatorname{av}$. In particular
$$
 \begin{split}
 Tf(x)&=\operatorname{av}_u f(x+S(u)),\qquad \bar f=M(f),\\
 V(f)&=M(f^2)-\bar f^2,\qquad
 C_T(f)=M(f\,Tf)-\bar f^2 .
 \end{split}
$$
Here $+$ on binary words is XOR. All label lengths are $O(L)$ with fixed constants. Only the large variable $x$ is subject to approximation in these expressions. A use of $Tf$ increases a common grid denominator by a polynomial factor in $H$. We will never iterate this denominator change a nonstandard number of times.

For tests of absolute value at most one, (S1) gives
$$
 \begin{split}
 -4\rho\le V(f)&\le1+\rho,\qquad |M(Tf)-\bar f|\le2\rho,\\
 |M(f\,Tg)-M(g\,Tf)|&\le4\rho .
 \end{split} \tag{S3}
$$
For each expression use the same tree wherever that expression recurs. The first lower bound uses $f^2-2\bar f f\ge-\bar f^2$. The second assertion uses one translated copy of $f$ per label. For the last, compare $M(f\,Tg)$ with the short average of the roots of $f(x)g(x+S(u))$, then compare these same roots after translating the variables by $S(u)$ with $M(g\,Tf)$. Each comparison costs $2\rho$.

On $m$ bits take $D_1$ the first power of two at least $m$. Let $f_i(x)=f(x+e_i)$ with $e_i=0$ at the dummy coordinates. Write $T_0 f=g$ for the lazy single-coordinate walk and set
$$
 \Delta(x)=D_1^{-1}\sum_{i=1}^{D_1}(f-f_i)^2,\qquad
 P(x)=D_1^{-1}\sum_{i=1}^{D_1}((f+f_i)/2)^2.
$$
Pointwise $\Delta/4=(f^2+T_0(f^2))/2-fg$ and $P=fg+(T_0(f^2)-f^2)/2$. Applying (S1) and (S3) gives
$$
 |V(f)-C_{T_0}(f)-M(\Delta)/4|\le4\rho,\qquad
 |M(P)-M(fg)|\le4\rho.
$$
Since $P\ge 2\bar f g-\bar f^2$, we have $C_{T_0}(f)\ge-12\rho$.

For the other direction replace the bits of $y$ by the bits of $x$ in order. The word before replacement $i$ uses the first $i-1$ bits of $x$ and the last $m-i+1$ bits of $y$, in exactly their order in the joint cube $(x,y)$. By short Cauchy, $(f(x)-f(y))^2$ is bounded by $m$ times the sum over $i$ of $(f-f_i)^2$ at these words. Thus (S1), using dummy insertion, gives
$$
 M_{x,y}((f(x)-f(y))^2)
       \le m\sum_{i=1}^{D_1}M((f-f_i)^2)+(1+mD_1)\rho .
$$
By (S2) and (S1) the left side differs from $2V(f)$ by at most $13\rho$. The sum divided by $D_1$ differs from $M(\Delta)$ by at most $2\rho$. Hence
$$
 2V(f)\le mD_1 M(\Delta)+(14+3mD_1)\rho .
$$
Using $D_1\le 2m$ and the lower bound on $V(f)$ if its estimate is negative, we obtain with slack
$$
        |C_{T_0}(f)|\le(1-1/(8m^2))V(f)+50\rho. \tag{S4}
$$
The negative side uses $C_{T_0}(f)\ge-12\rho$ and $V(f)\ge-4\rho$.

### 6. One derandomized square

Let $T'$ use $S(a)+S(R_s(a,b))$ as in (16), let $g=Tf$, and set $\delta=4^{-l}$. For fixed $x$, put $z_u=f(x+S(u))$. The short label graph gives
$$
 \left|\operatorname{av}_{a,b} z_a z_{R_s(a,b)}-g(x)^2\right|
                         \le\delta\big(T(f^2)(x)-g(x)^2\big).
$$
Apply (S1) to the two inequalities. For the first term use the family
$F_{a,b}(x)=f(x)f(x+S(a)+S(R_s(a,b)))$ translated separately by $S(a)$. For the term $T(f^2)$ use the translates of $f^2$. The total absolute weight in each inequality is at most four. The average of the untranslated roots of $F_{a,b}$ differs from $M(f\,T'f)$ by at most $2\rho$. Consequently
$$
 |M(f\,T'f)-M(g^2)|\le\delta(M(f^2)-M(g^2))+6\rho .
$$
By (S3), $|\bar g^2-\bar f^2|\le4\rho$. Using also $V(g)\ge-4\rho$ gives
$$
                |C_{T'}(f)|\le(1-\delta)V(g)+\delta V(f)+32\rho. \tag{S5}
$$
In particular the coefficient multiplying the old variance is $\delta$, and the variance of $g$ carries the complementary coefficient. A bound by $V(g)+\delta V(f)$ alone would lose the initial small gap.

### 7. A single formula for the induction tests

Fix one test $f_*$ of absolute value at most one. For stage $j$ the description is just a sign string for **all** stages $J-1,J-2,\ldots,j$ in that order. There is no need to quantify over subsequences. For each stage $i$ reserve a block consisting of one selector bit and the label for $T_i$. Append blocks in descending order. Given the seed, define
$$
     F_{j,c}(x,\text{seed})=
     \left(\prod_i w_i\right)
     f_*\left(x+\sum_{\text{selected }i} S_i(u_i)\right),
     \qquad
     w_i=\begin{cases}
           c_i&\text{if selected},\\
           \alpha_i&\text{otherwise}.
          \end{cases}
$$
Here $c_i=\pm1$ and $\alpha_i=1$ in the initial phase and its two extra steps, then $\alpha_i=\lambda_i=2^{-v_i}$. Compute the product by summing the unselected exponents and the parity of the selected negative signs. The shift sum is bitwise XOR. Both calculations are short. An entry of $S_i$ uses the leaf-path evaluator of §8.5, which uses only rotation formulas and short operations. No evaluator for $F$ occurs inside a shift.

Put $h_{j,c}(x)=M_{\text{seed}}(F_{j,c}(x,\text{seed}))$, always returning a value on the same dyadic grid in $[-1,1]$. Use $f_*$ exactly at the empty description, taking a common refinement of its grid with the rounding grid when needed. There are $O(L^2)$ seed bits and $O(L)$ sign bits. Individual seed values have common denominator bounded by the grid denominator of $f_*$ times $2^{\sum v_i}$, which is polynomial in $H$. This definition uses one estimate on the combined seed, with the input generated from the stage and the code.

If $f=h_{j+1,c}$, $g=T_j f$ and $v_\pm=(\alpha_j f\pm g)/2$, then
$$
                 |h_{j,c\pm}(x)-v_\pm(x)|\le 4\rho \quad\text{for all }x. \tag{S6}
$$
Indeed, the new block is a short suffix. For a fixed suffix the old seed function is multiplied by $\alpha_j$ or evaluated at $x+S_j(u)$ with the indicated sign. Its lower tree agrees at the interface with the corresponding scaled value of $h_{j+1,c}$ within $2\rho$ by (S1). Above the interface compare with the exact suffix average, costing at most $\rho$ more. One further $\rho$ covers the empty convention. The new block can be appended because the shifts commute. The two sides of (S6) are compared from their formulas at the current stage, so the bound is independent of the number of earlier stages.

### 8. Polarization and errors

At stage $j$ assume for every valid code $c'$ of length $J-j$ that
$$
            |C_{T_j}(h_{j,c'})|\le\lambda_j V(h_{j,c'})+E_j . \tag{S7}
$$
Here is the error calculation for extending this to $j+1$. Drop subscripts on $T,\alpha,\lambda$ in this calculation. First use the exact $v_\pm$ from (S6). By (S1) and (S3),
$$
 \begin{split}
 \big|C_T(v_+)-C_T(v_-)-\alpha V(g)\big|&\le 20\rho,\\
 \left|V(v_+)+V(v_-)-\tfrac12(\alpha^2 V(f)+V(g))\right|&\le 20\rho .
 \end{split} \tag{S8}
$$
For the first line expand the difference before averaging. It equals $\alpha(f\,Tg+g\,Tf)/2$ pointwise. Passing to roots costs at most $3\rho$. Replacing $M(f\,Tg)$ by $M(g\,Tf)=M(g^2)$ costs at most $2\rho$ after scaling, since $Tf=g$. If the two identical functions are evaluated by different formulas, use another $2\rho$. For the means, each $\overline{v_\pm}$ is within $2\rho$ of $(\alpha\bar f\pm\bar g)/2$, so the squared means cost at most $8\rho$ together. Replacing $\bar f\bar g$ by $\bar g^2$ costs at most $2\rho$. The second line uses $v_+^2+v_-^2=(\alpha^2 f^2+g^2)/2$ and the same mean bounds.

For tests within $4\rho$ pointwise, their exact walk averages are also within $4\rho$. Their squares and the products with their walk averages differ by at most $8\rho$ pointwise. By (S1) the two values of $V$ differ by at most $22\rho$, and the same holds for $C_T$. Applying (S7) to the two codes in (S6) and using (S8) therefore gives
$$
          \alpha V(g)\le
          \frac{\lambda}{2}\bigl(\alpha^2 V(f)+V(g)\bigr)
                                     +2E_j+160\rho .
$$
For $\alpha=1$ and then for $\alpha=\lambda>0$, respectively, we get
$$
 \begin{split}
 V(g)&\le \frac{\lambda}{2-\lambda}V(f)+4E_j+320\rho,\\
 V(g)&\le\lambda^2 V(f)+(4E_j+320\rho)/\lambda .
 \end{split} \tag{S9}
$$
These are precisely the two estimates needed for (S5). One does not assume (S7) for arbitrary large-cube functions, or even for $g$.

Use the schedule of §8.4. In the first phase put $\gamma=1-\lambda$ and $\delta=1/64$. The new gap before rounding down is at least $(63/64)2\gamma/(1+\gamma)\ge 5\gamma/4$ when $\gamma\le1/2$. For the two extra steps the coefficient map is $u\mapsto(63/64)u/(2-u)+1/64$, whose second iterate at $1/2$ is $373/1696<1/4$. In the second phase $\delta=\lambda^2$ gives coefficient at most $2\lambda^2$. Replacing a coefficient by a larger one in $[0,1]$ costs at most $4\rho$ if $V(f)$ is negative. Thus a common upper bound for the new error is $2^{v_j}(4E_j+400\rho)$ with $v_j=0$ in the first phase, including the two extra steps.

For explicit uniform bounds let $R=H^{20}\zeta$ and take $E_0=R$ and $E_{j+1}=8\cdot2^{v_j}(E_j+R)$. This dominates all errors above, since $400\rho<R$ for infinite $H$. Dividing by $R$, the recurrence is on small integers. Inductively
$$
             E_j/R\le 2^{4j+\sum_{i<j}v_i}.
$$
Indeed $E_j/R\ge1$ and the next factor is at most $16\cdot2^{v_j}$. If $J+\sum v_i\le K L$, this is at most $(2H)^{4K}$. The exponents in the high-accuracy phase obey $v_{i+1}-1=2(v_i-1)$ from $v_i=2$, so their sum before stopping at $(P_0+2)L$ is $O_{P_0}(L)$. The first phase has $O_C(L)$ stages since the gap grows by $5/4$ from $1/(8m^2)$. These inequalities can use integer powers with $O_{C,P_0}(L)$ bits and bounded induction on the schedule. For instance four initial updates more than double the gap whenever all four are performed. The total label length is the initial $O_C(L)$ plus $128$ times the sum of walk lengths, hence also $O_{C,P_0}(L)$.

Now $D>10K+P_0+50$ makes $E_J$ smaller than $H^{-P_0-2}$ for sufficiently large $H$. This proves (S7) by a bounded induction with a single sign-code quantifier. All larger formulas are fixed compositions of the estimation operation on already defined tests. Taking the two starting tests $(\mathbf{1}_U\pm\mathbf{1}_V)/2$ gives the bilinear bound by subtraction, as in (S8), using symmetry in (S3). The final coefficient is at most $2^{-(P_0+2)L}\le H^{-P_0-2}$. The joint estimate over $x$ and one label with the label last differs from $M_x(\mathbf{1}_U\,T_J\mathbf{1}_V)$ by at most $4\rho$, by the short suffix comparison and (S1). This gives (13) with room to spare. Other bit orders use the swap estimate in §7.

### 9. What the small graph proof must supply

The only external graph input to the preceding induction is the exact covariance inequality for one fixed family $z_u$ with parameters, at labels of length $s\le C_1L$. Here is a check on the formalization of §8.2. All averages in this subsection are exact short sums. For an integer vector $v$ with $N=2^s$ entries use the centered vector $Nv-(\sum v)\mathbf{1}$ to express the norm inequality without division by $N$. An assertion of contraction by $1/4$ means a factor of $1/16$ in the sum of squares. A common scale of the input cancels. In particular only the **integer entries before centering** need satisfy the input bit bound.

For $s\le\lfloor L/8\rfloor$ let $b_s=L^4-sL^2$. Code all rotations up to this level together and quantify over vectors of $2^s$ signed integers with magnitude below $2^{b_s}$. Even allowing sign bits and table delimiters, $2^s(L^4+O((s+1)2^{128}))<H$ eventually. The fixed-degree starting graphs of §8.2 have standard size. Their Fourier argument is a finite rational sum-of-squares calculation, valid for nonstandard integer entries as well. A parity indexed by a nonzero binary coefficient vector corresponds to a nonzero field polynomial of degree at most $511$ evaluated at a uniform element of $\mathbb F_{2^{32}}$. The second field element cancels its sign except at a root. This gives bias below $1/100$.

In the induction step the tensor graph has the two child kernels $A,B$ acting on separate coordinates. Write a centered function as its mean over the first coordinate and the remainder. The first term is centered in the second coordinate. The second term has mean zero on every first-coordinate slice. After applying $A,B$ the two terms remain orthogonal, since coordinate means are preserved. The first term contracts by $B$, the second by $A$ followed by a nonexpanding average. These claims require one child inequality per specified slice, never a choice of a collection of certificates. The tensor contracts by $1/4$, so its square contracts by $1/16$ in norm.

Writing $P$ for port averaging, $U$ for the port graph, and $J'$ for edge reversal, the new walk is $UJ'U$. The operator $PJ'P$ acts on port means by the squared tensor. On a centered input the three terms
$$
                   PJ'P,\qquad (U-P)J'U,\qquad PJ'(U-P)
$$
sum to the walk and have norm bounds $1/16,1/100,1/100$ times the input norm. Use $(x+y+z)^2\le3(x^2+y^2+z^2)$ and $3(1/256+2/10000)<1/16$ to conclude without square roots. The edge reversal is a permutation by the reverse path rule. Reindexing here uses only the graph of a short bijection as in §1.

To check the bounds in child applications, from a parent vector any slice, subtraction of a coordinate mean or centering costs at most $s+2$ additional bits after a common denominator is cleared. A normalized graph step costs at most the constant number of port bits plus one. Only a fixed number of such operations intervenes before each child application, including the second application to square the tensor. Thus the growth is bounded by $C'(s+1)<L^2$ for a standard $C'$ at these levels, whereas $b_{s_i}-b_s\ge L^2$ for either child. This proves closure of the vector bounds for the internal induction. The square of a norm is used for testing an inequality, never as the input vector for a child.

Above this cutoff the child bit lengths are at most half the parent length rounded up. For example $\lceil\log_2(16C_1)\rceil+2$ levels of unfolding suffice for $C_1\ge1$. There are a fixed number of substitutions of formulas, with branch choices for the cutoff. The starting entries of the specified vector have a common polynomial denominator and bounded magnitude. Clearing the denominator uses $O(L)$ bits. Each of the fixed number of substitutions costs $O_{C_1}(L)$ more. At the cutoff all the needed slice vectors can be packed individually within the proven bound. No higher-level vector is quantified over.

For a walk of $j$ label steps the function at a vertex is defined directly by averaging over the $2^{128j}$ paths. For $j\le C_2L$ this length is polynomial in $H$. A path uses the bounded rotation formula and a short iteration. Clearing the common path denominator adds at most $128j$ bits, so the preceding one-step argument applies to this same formula with $j$ as parameter. Splitting off one step and inducting on $j$ gives the factor $16^{-j}$ in mean square. Short Cauchy applied to the centered initial and final vectors gives the covariance bound with factor $4^{-j}$ used in (S5).

### 10. Scope of the check

This calculation gives a way to implement the induction without a sequence of nested rounding operations or a table of large tests. Its dependencies are the uniform averaging-tree assertion of §6, short iteration and summation, and elementary bounded arithmetic on the displayed codes. The direct walk calculation needs fewer changes of variable than the full calculus in §7. The later hashing argument still uses that calculus, including reordering label blocks. This supplement does not check every application in §§1–6 or §§9–10, formalize the construction in a proof assistant, or give a complete syntactic translation to Frege.

## References

[1] J. Buresh-Oppenheim, P. Beame, T. Pitassi, R. Raz and A. Sabharwal. [Bounded-depth Frege lower bounds for weaker pigeonhole principles](https://homes.cs.washington.edu/~beame/papers/wphp.pdf). *SIAM Journal on Computing* 34 (2004), §§3 and 5, in particular Corollary 5.18.

[2] P. Pudlák. [The lengths of proofs](https://users.math.cas.cz/~pudlak/length.pdf). *Handbook of Proof Theory* (1998), Theorem 10.2.2.

[3] J. Håstad. [On the correlation of parity and small-depth circuits](https://people.kth.se/~johanh/paritycorr.pdf). *SIAM Journal on Computing* 43 (2014), 1699–1708.

[4] B. Rossman. [Subspace-invariant AC0 formulas](https://www.math.toronto.edu/rossman/invariant.pdf). See the discussion of the sharp circuit size bound for parity.

The sections cited without a bibliographic number refer to the 12 December research draft. The constructions in Part II use the derandomized squaring and zig-zag products referenced there.
