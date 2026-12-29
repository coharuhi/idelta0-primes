# One shear per section

*A short sample and a fold for the weak pigeonhole principle*

[PDF](idelta0-primes-proof.pdf) · [LaTeX source](lk/leanless/OneShear.tex) · [Two numbers for a fold](two-numbers.pdf) · [Primitive LK replay](primitive/README.md)

December 2026 research draft. For the argument used by the existing formalization and the number-theoretic applications, see [revision 17](revision-17/idelta0-primes-proof.md).

Suppose every one of $2n$ pigeons has at least one hole among $n$. Look at the pigeons lying over a single hole. In the absence of a collision this set has at most one element. At the other end, the pigeons lying over *all* the holes fill the entire source. Can we get from the first observation to a contradiction without counting any of the intermediate sets exactly?

**The target** Write $[m]=\{0,\ldots,m-1\}$. Work with bounded induction in the language of arithmetic extended by the binary relation $R$. For every $n>0$ the desired implication is

$$
(\forall x<2n\ \exists y<n\ R(x,y))
 \ \Longrightarrow\
 \exists x,z<2n\ \exists y<n\ (x\ne z\land R(x,y)\land R(z,y)).
$$

No row of $R$ is required to be single-valued.

### Three ideas

**1** Project the pigeons over a small interval into a smaller cube. A projection cuts the cube into sections, moves them and forgets the section number. A bound on overlaps controls the loss.

**2** Use the same direction for every section. Multiply the amount of movement by the section number. In a collision only the difference between the two moves matters. That difference is uniform whenever the sections are distinct.

**3** Work with scores that respect binary splits up to a small error. One short sample at each prefix works simultaneously for the many tests in a calculation. This lets us take actual averages throughout the overlap argument.

### Scope

This is a mathematical proof draft for scrutiny. Its conclusion concerns the free relation itself, with no restriction on $n$. Sections 1–5 use the scores. Sections 6–10 construct them. Sections 11–12 explain why the constructions admit bounded formulas. A separate LK certificate for the same statement has passed replay. It uses a different counting argument based on \[1\]. It does not certify the simplifications here.

## 1 The last step comes first

Start with $4n$ and square it 512 times to get $X$. Set $H=1+\lfloor\log_2X\rfloor$. This makes $H\ge 2^{512}$ and keeps it within a fixed factor of the input bit length. The generous lower bound simplifies the estimates in Section 11. Take the least power of two $\ell$ with $q=2^\ell\ge H$. Then $q<H^2$. Write

$$
p=q^{32},\qquad D=q^3,\qquad
 A=q^J\ge 4n\quad(J\text{ least}),\qquad \tau=16q^{-4}.
$$

In particular $1\le J\le1+q/\ell$, $A<4nq$ and $\ell$ is even. All the cubes $[Dq^j]$ have an even number of bits, at most $2H$. We use the high bits first.

**Padding** For $2na+s<A$, $s<2n$ and $t<n$, put

$$
G(2na+s,na+t)\quad\Longleftrightarrow\quad R(s,t).
$$

All other pairs are absent. The output is below $A/2+n\le3A/4$. The relation is total on $[A]$. Equal outputs force the same copy number $a$ and the same $t$. A collision would therefore give one in $R$. Regard $[A]$ as the initial part of $[DA]$.

**Two properties of a score** For indicators on a cube write $M(B)$ for a score between zero and one. Put $e=q^{-12}$. We will construct the following tools.

**a** A point, an initial segment of dyadic length, and the empty set have their usual densities within $e$. A union of $k\le q$ sets has score at most the sum of their scores plus $(k+1)e$.

**b** For $B\subseteq[Dq^{j+1}]$, fold the $q$ sections into $[Dq^j]$ using the allowed moves of Section 3. If all resulting images have score at most $t\le 2/D$, then

$$
qM(B)\le t+\tau. \tag{1}
$$

**The induction** For each aligned target interval $I$ of width $q^j$, project its inverse image under $G$ by *any* sequence of $J-j$ allowed folds. We claim its score is at most

$$
t_j=D^{-1}+(2j+1)\tau.
$$

At $j=0$ the interval is one hole. All the projections are functions, so the set is empty or a point. For a parent split the interval into $q$ children. Project each child’s inverse image by the current sequence. Every further fold has score at most $t_j$ by induction. Since $t_j\le 2/D$, (1) bounds each current child by $(t_j+\tau)/q$. Take the union and use $(q+1)e\le\tau$. This gives $t_{j+1}$.

At the root just $3q/4$ children cover the entire source. Its score is at least $1/D-e$. Applying (1) to those children gives

$$
1/D-e\le \tfrac34(1/D+2J\tau)+(q+1)e.
$$

This is impossible since $2JD\tau=32J/q<1/8$ and $(q+2)De<1/8$. The upper bound on a union allows overlaps between preimages.

The gain occurs at the root. The full source occupies $1/D$ of its padded cube. Each of the $3q/4$ pieces is charged about $1/(qD)$, leaving a gap of nearly $1/(4D)$ for errors.

## 2 A common sample for many tests

Here is the tool we will build. A menu is a fixed bounded rule $f_a(x)\in[-1,1]$ with a numerical index $a<p^6$, where $p$ is the field size of Section 7, on words $x$ of $N\le 2H$ bits. The values are rationals on a common grid of denominator polynomial in $H$. A menu can include different kinds of tests by using some index bits to specify the kind. Other numerical parameters remain fixed throughout a comparison.

**Sampling lemma** At every prefix $\sigma$ of length $j$ there is a bounded rule giving a list of $p^3$ completions, where $p=q^{32}$. Use the *same list* for all the tests in the menu. Let $f_j(\sigma)$ be the actual average of a test on that list. Simultaneously for all the tests,

$$
\left| f_j(\sigma)-\tfrac 12\big(f_{j+1}(\sigma 0)+f_{j+1}(\sigma 1)\big)\right|
                    \le\theta,\qquad \theta=q^{-14}.                    \tag{2}
$$

At a leaf the value is exact. A list is given by its entry formula. We need never write it out.

Write $\nu f$ for the root average in one menu. Within that menu we can use ordinary finite probability, including linearity, positivity and Cauchy’s inequality. Use a single-test menu with canonical choices for the score $M(f)$ of Section 1.

**Comparing trees** A linear inequality $\sum a_i f^i\le b$ at every leaf gives the same inequality at the roots up to $e\sum|a_i|$. The tests can come from different menus. Induct from the leaves, allowing $h\theta\sum|a_i|$ after $h$ steps. Here $N\theta\le e$. This proves the union estimate and shows that two scores for the same test differ by at most $2e$. A dyadic prefix has an explicit exact tree, returning zero on a disagreement and otherwise $2^{-k}$ when $k$ required bits remain. Clear its denominator by a single power of two of at most $N+1$ bits.

**Permutations** A fixed XOR translation permutes child pairs, so a translated test has a tree with the original root. A flip of one bit controlled by the other bits also costs at most $2e$. Indeed the sum of a test and its fixed flip agrees at the leaves with the corresponding sum after the controlled flip. Compare the four trees and divide by two.

**Revealing a group of bits** Fix the tree used for the score of one test. After a given prefix, make the next $k$ bits uniform and take the actual average of the values at those $2^k$ descendants. It differs from the current value by at most $k\theta$. This follows by induction from (2) when $2^k$ is polynomial in $H$. We will reveal just one pair of field elements at a time.

## 3 Three numbers specify a fold

Write the $N=2r$ bits left after removing a section label as two rows $X,Y$. Read high bits first, alternating $Y,X$. In each row group bits from the low end into blocks of $k=16\ell$. Regard the blocks as coefficients of polynomials in $Z$ over a binary field $\mathbb L$ of size $P=q^{16}=2^k$. A leading block can be partial. Section 11 constructs this field and its larger companion $\mathbb K$ of size $p=P^2$ for the sign lemma.

Choose a direction $d_c=(1,c)$ and set $L_c(X,Y)=Y+cX$. The crucial fact is $L_c d_c=0$ in characteristic two. For $c,a,b\in\mathbb L$, write

$$
T_{c,a,b}z=z+d_c\big(aZ L_c z+b\big),\qquad z=(X,Y).
$$

Here $b$ is a constant polynomial. Discard all bits above the visible rows. Each output bit is its input bit plus a function of strictly lower blocks, or a constant. Thus discarding high bits commutes with the move. Updating blocks from highest to lowest implements $T_{c,a,b}$ by at most $N$ controlled bit flips. This costs at most $2Ne$ on scores.

**The fold** Regard the $q$ section numbers as distinct field elements. One label $(c,a,b)$ specifies the fold on every section. Send

$$
(s,z)\longmapsto T_{c,sa,sb}z .
$$

Section zero stays put. All sections move in the same direction.

**The difference of two moves** A move leaves $L_c z$ unchanged on untruncated polynomials. Thus moves in the same direction compose by adding their parameters, even after truncation. Each is its own inverse. To compare sections $s\ne t$, undo the move of section $t$. What remains on section $s$ is precisely

$$
T_{c,(s+t)a,(s+t)b}.
$$

As $a,b$ vary, the two new coefficients run through all pairs once. Only this relative movement matters. No independence of the two sections is required.

**The average we must understand** Let $P_cF$ denote the average of $F(T_{c,a,b}z)$ over $a,b$ for fixed $c$. Addition of parameters permutes the terms, so $P_cF$ is invariant under every such move. After undoing one section, an overlap with another test $G$ takes the form

$$
\mathop{\mathrm{av}}_c \nu\big((P_cF)G\big).
$$

We want this close to $M(F)M(G)$. We will reveal $G$ one block pair at a time, keeping $P_cF$ unchanged throughout.

## One inequality used three times

Here is the common calculation behind the fold and the sign lemma. A collection of vectors can have many members, and some may coincide. It is enough to bound, for each member, the sum of its positive overlaps with the others.

Take an ordinary finite inner product, a sum of products with nonnegative weights. We allow a sum on one coordinate and an average on another. Write $\|V\|^2=\langle V,V\rangle$.

**Row sum estimate** Suppose $V_1,\ldots,V_m$ satisfy

$$
\langle V_i,V_j\rangle\le H_{ij}=H_{ji},\qquad H_{ij}\ge 0,
       \qquad \sum_j H_{ij}\le K .
$$

Then for all $a_i\ge 0$ and all $g$,

$$
\left(\sum_i a_i\langle g,V_i\rangle\right)^2
                  \le K\|g\|^2\sum_i a_i^2.                       \tag{*}
$$

Indeed put $V=\sum_i a_i V_i$. By $2a_i a_j\le a_i^2+a_j^2$ and symmetry,

$$
\|V\|^2\le\sum_{i,j}a_i a_jH_{ij}
           \le\tfrac12\sum_{i,j}(a_i^2+a_j^2)H_{ij}
           \le K\sum_i a_i^2.
$$

Use Cauchy’s inequality on $\langle g,V\rangle$. Everything can be written with integer numerators by clearing common denominators.

### Two useful forms

**Average agreement** With weights $1/m$, the square of the average correlation with $g$ is at most $K\|g\|^2/m$.

**Many possible readings** With $a_i=\max(0,\langle g,V_i\rangle)$, the left side in (\*) is $(\sum_i a_i^2)^2$. Hence $\sum_i a_i^2\le K\|g\|^2$, including the case in which every reading scores zero.

### Where to look for the overlaps

**4** The vectors are a centered test after the different moves. Two different slopes give almost zero overlap.

**7** The vectors are signs of different polynomials. Two different polynomials agree at few points.

**8** The vectors are graphs of competing words. Repeated competitors can be charged to their points of agreement with the true word.

## 4 Averaging along one line

Fix a pair of blocks of the same degree. Let $Y_*$ be a test in $[0,1]$ determined by the prefix through this pair. Let $B_c$ average over adding $d_c u$ at this pair, for uniform $u\in\mathbb L$, truncating to visible bits. This is a line average. For $U_c=P_cF$ assume $\nu U_c\le4/D$, where $F$ is an indicator. All averages $\nu$ below use one sample, specified in Section 5.

We can insert the line average in the direction of motion,

$$
\left|\nu(U_cY_*)-\nu(U_c B_cY_*)\right|\le q^{-7}+2Ne .         \tag{3}
$$

**Cancellation** Put $h=Y_*-B_cY_*$. Then $|h|\le1$ and $B_ch=0$. For a block of positive degree take the $P^2$ vectors $h\circ T_{c,a,b}$, using $\nu$ for the inner product. The sum of the positive overlaps of any one vector with all the others, including itself, is at most

$$
K=P+2eP^2.                          \tag{4}
$$

Number blocks by polynomial degree, starting at zero. At block zero averaging the constant term $b$ already gives $P_ch=B_ch=0$. In this case skip (4) and go straight to the estimate on $\nu(U_ch)$.

At block $j>0$, fix $(a,b)$ and let $(a',b')$ vary. Consider any pair with $a\ne a'$. For each $u\in\mathbb L$ translate the input $z$ by the fixed mask

$$
(0,u)Z^{j-1}+d_c\,au Z^j .
$$

In the first image, the change in block $j$ is $d_c(au+au)=0$. In the second it is $d_c(a+a')u$. No higher block changes, because $L_c d_c=0$. The change one block lower is invisible to $h$.

In the product of the two evaluations of $h$ the first stays fixed, and the second averages to zero over $u$. This holds separately at every sampled point. A fixed translation changes the sample average by at most $2e$ by Section 2. There are $P$ choices with equal slope, each contributing at most one. This proves (4).

**Using invariance** For each move $T$ in $P_c$, $(U_ch)\circ T=U_c(h\circ T)$. Its sample average differs from $\nu(U_ch)$ by at most $2Ne$. Average over $T$ and use the average form of (\*) with $m=P^2$ and $g=U_c$. Since $\nu(U_c^2)\le\nu U_c$,

$$
|\nu(U_ch)|\le 2Ne+|\nu(U_c P_ch)|
 \le 2Ne+\sqrt{(4/D)(P^{-1}+2e)}\le 2Ne+q^{-7}.
$$

This proves (3). The small density of a section is useful in the last inequality, which follows by squaring.

## 5 A line in a random direction

Let $B$ average over the entire block pair. Write $B_\infty$ for the vertical line average, obtained by adding $(0,u)$. At every point,

$$
\mathop{\mathrm{av}}_c B_c Y_* - B Y_* = (Y_*-B_\infty Y_*)/P .
$$

Indeed the displacements $(u,cu)$ with $u\ne0$ give every nonvertical displacement once. For $u=0$ we count the origin $P$ times in place of the vertical line. This identity survives truncation to any partial block by applying it before discarding the invisible bits.

**The direction also occurs in the other factor** We cannot simply replace $B_cY_*$ by its mean inside $\nu(U_c B_cY_*)$. Instead put $W_c=B_cY_*-BY_*$. This difference is invariant under translation along the line. Moving the first factor of $\nu(W_c^2)$ back by every such translation costs at most $2e$ and gives

$$
\nu(W_c^2)\le \nu\big((Y_*-BY_*)W_c\big)+2e.
$$

To see this directly, translate the product $(Y_*-BY_*)W_c$ and average it over the line. The result at each point is $W_c^2$. Averaging the inequality over $c$ and using the displayed identity gives

$$
\mathop{\mathrm{av}}_c \nu(W_c^2)\le P^{-1}+2e.
$$

Cauchy’s inequality on the directions and the sample now yields

$$
\left|\mathop{\mathrm{av}}_c \nu(U_c W_c)\right|
                       \le\sqrt{(4/D)(P^{-1}+2e)}\le q^{-7}.
$$

### One test stays still

Take the canonical tree of $G$. Let $G^i$ be its value after revealing $i$ whole block pairs from the top. Then $G^0=M(G)$ and the last value is $G$. Use $Y_*=G^{i+1}$ in (3) and in the preceding calculation. The whole-block average of $Y_*$ differs from $G^i$ by at most $2k\theta\le e$ pointwise. We obtain

$$
\left|\mathop{\mathrm{av}}_c\nu\big(U_c(G^{i+1}-G^i)\big)\right|
                        \le 2q^{-7}+(2N+1)e .
$$

There are at most $N/2$ steps. Sum them. The only other estimate needed is $|\nu U_c-M(F)|\le (2N+2)e$, from the move and menu comparisons in Sections 2 and 3. Thus

$$
\left|\mathop{\mathrm{av}}_c \nu(U_cG)-M(F)M(G)\right|
       \le \tfrac N2\big(2q^{-7}+(2N+1)e\big)+(2N+2)e .
$$

We used two cancellations. Different slopes suppress variation along a line. Averaging the direction suppresses what remains of the variation across the lines.

## The price of one fold

Let $F,G$ be indicators of sections $s\ne t$ before moving, both with scores at most $3/D$. Fix the tree of $G$ before choosing the common sample $\nu$.

**What goes in the menu** Include $F,G,U_c$, the moved indicators, their products and the products obtained when one move is undone. Include the products in Sections 4 and 5 for every block, with their translates and intermediate tests for the controlled flips. This is a fixed family of bounded tests. A test needs its kind, at most six field elements (a direction, two pairs of coefficients and a translation parameter), a block and a bit position. Even $1000(N+1)^2P^6<p^6$. The denominator of each test is polynomial in $H$, as we take a fixed number of products and averages. All comparisons are made on this one sample.

**A pair of sections** We have $\nu U_c\le3/D+(2N+2)e\le4/D$, as assumed above. Replacing a moved product’s score by its average on the common sample costs at most $2e$. Undoing the move of section $t$ costs at most $2Ne$. Section 3 then gives the average $\mathop{\mathrm{av}}_c \nu(U_cG)$ exactly. Adding these costs to the estimate on the previous page, using $N\le2H\le2q$, gives

$$
\mathop{\mathrm{av}}_{c,a,b} M\big((F\circ T_{c,sa,sb})(G\circ T_{c,ta,tb})\big)
       \le M(F)M(G)+3q^{-6}.                                      \tag{5}
$$

**All the sections** Let $p_s$ be their scores before moving. Each moved section lies inside the folded union. Under (1)’s hypothesis this gives $p_s\le t+(2N+2)e\le3/D$, where $t$ now denotes the bound on the folded score. At every point, the number of hits is at most the union indicator plus the number of ordered pairs of distinct hits. Compare roots and average over labels. By (5) each ordered pair costs at most $9/D^2+3q^{-6}$. Moving all sections costs $2Nqe$. Comparing the first $\ell$ levels of the tree of $B$ with the chosen section roots costs at most $2qe$ after scaling. Hence

$$
qM(B)\le t+q^2(9/D^2+3q^{-6})+(2Nq+1+3q+q^2)e\le t+16q^{-4}.
$$

This proves (1).

All folds are functions. The images of different sections may overlap arbitrarily for a particular label. The average over labels suffices because the induction hypothesis covers every label.

## 6 Small rows describe much longer rows

Let $1\le b\le16H$, $D_0=2^b$ and $r=\lceil\log_2(b+1)\rceil$. A description $c<D_0$ gives a row of $r+1$ words of $b$ bits via a fixed total bounded function $E(c,i)<D_0$, defined for $0\le i\le r$.

**Missed update** There are $c,i,w$ for which changing just $E(c,i)$ to $w$ produces a row that no description gives. This row can still be read one word at a time using $c,i,w$.

### A general observation

For any $1\le k\le b$, suppose a decoder $D$ with $k+1$ entries per row permits every single update. From state $u$ on reading a bit $s$ move to $D(u,s)$. For a path $\sigma$ of length $j\le k$, a description $c$ records the computation if

$$
D(c,0)=u,\qquad D(c,t+1)=D(D(c,t),\sigma_t)\quad (t<j).
$$

Set entry zero first and then change the next unused entry. Bounded induction on the number filled gives a record. Any two records agree up to the last required entry, by induction on position. Write $T_j^D(u,\sigma)$ for the final state. Comparing the records one position apart gives

$$
T_{j+1}^D(u,s\sigma)=T_j^D(D(u,s),\sigma).
$$

For each fixed bounded rule $g$ assigning a state to a $k$-bit path, possibly with parameters, prove by induction on $j$ that

$$
\forall \pi\in\{0,1\}^{k-j}\ \exists u<D_0\
 \forall \sigma\in\{0,1\}^{j}\quad T_j^D(u,\sigma)=g(\pi\sigma).
$$

At zero take $g(\pi)$. At the next step use two updates to make the two states obtained for $\pi0,\pi1$ the first two entries of one row. The displayed recurrence gives the claim. At $j=k$ one root represents $g$ on every path.

### Use the observation twice

Suppose $E$ permits every update. Apply the observation with $k=r$, $D=E$. Use the resulting tree to define $D'(u,i)=T_r^E(u,i)$, reading $i$ as an $r$-bit path. Since $2^r\ge b+1$, this supplies entries $0,\ldots,b$. Every single update of $D'$ is possible. Indeed take $g$ to read the old row except at the requested index, and return zero beyond $b$.

Now apply the observation with $k=b$, $D=D'$ and $g(x)=(T_b^{D'}(x,x)+1)\bmod D_0$. Evaluate at the representing root itself. A state would be its own successor modulo $D_0\ge2$.

## 7 Read a row as a polynomial

Here $v=32\ell$ and $\mathbb K$ is the binary field of size $p=2^v$. These parameters are fixed for both uses of the sign lemma.

**The sign lemma** Take $b\le 16H$, $r=\lceil\log_2(b+1)\rceil$ and $l=(r+2)v\le b$. Suppose each $(b-l)$-bit word $a$ specifies a bounded predictor $g_a\colon\mathbb K^3\to[-1,1]$ on a common short rational grid. There is a bounded sign $h$ for which

$$
\mathop{\mathrm{av}}_{x,y,u}g_a(x,y,u)h(x,y,u)<\eta=q^{-15}
                        \quad\text{for every }a.                  \tag{6}
$$

To get an absolute bound, include both signs among the predictors.

Take any row of $r+1$ words from Section 6. Read word $i$ in blocks of $v$ bits as the coefficients of a polynomial $P_i(X)$ over $\mathbb K$, padding the last block with zeros. Its degree is at most $d=\lceil b/v\rceil-1$. Use one variable for positions in a word and one for positions in the row. For a fixed nonzero binary coordinate $\lambda$ on $\mathbb K$ put

$$
h(x,y,u)=(-1)^{\lambda(u\sum_{i=0}^r P_i(x)y^i)}.
$$

We will show that if a predictor $g=g_a$ succeeds, its index and $l$ more bits suffice to recover *every word* of the row.

### How much evidence can one value receive?

Fix $x$. For $C\in\mathbb K^{r+1}$ put $H_C(y,u)=(-1)^{\lambda(u\sum C_i y^i)}$. Use the average over $y,u$ as inner product. For $C\ne D$, $\langle H_C,H_D\rangle\le r/p$. Indeed the polynomials agree at most $r$ times. Elsewhere multiplication by their nonzero difference permutes $u$, and the product sign is balanced.

For a proposed value $P_i(x)=z$ take the best correlation consistent with it, or zero if negative. This gives a score just from the predictor,

$$
W_i(x,z)=\max\big(\{0\}\cup
       \{\langle g(x,\cdot,\cdot),H_C\rangle:C_i=z\}\big).
$$

Choose a maximizing vector $C(z)$ for each positive score and any vector with $C_i=z$ otherwise. The $p$ vectors $C(z)$ are distinct. Their signs have diagonal overlap one and all other overlaps at most $r/p$. Thus the row sum is at most $r+1$. The second form of (\*) gives

$$
\sum_z W_i(x,z)^2\le r+1 .
$$

There is no need to store all the maximizers at once. Each score is obtained by a bounded search.

## 8 One point separates all the words

Suppose $\mathop{\mathrm{av}}_{x,y,u}gh\ge\eta$. Call a word $P$ good for position $i$ if

$$
\mathop{\mathrm{av}}_x W_i(x,P(x))\ge\eta .
$$

Each $P_i$ is good. Indeed at each $x$ use $C=(P_0(x),\ldots,P_r(x))$ in the maximum. All these values together take only $(r+1)v$ bits.

**Count ambiguous points** Fix $i$ and put $P=P_i$. Suppose there are $m>0$ points $s$ at which a different good word has the value $P(s)$. For every such point take the least competing word $Q_s$. Any one word can be chosen at most $d$ times by the root bound.

Use the inner product $\langle f,g\rangle=\mathop{\mathrm{av}}_x\sum_z f(x,z)g(x,z)$. The vector $V_s(x,z)=\mathbf 1_{Q_s(x)=z}$ has inner product at least $\eta$ with $W_i$. The overlap of two such vectors is their fraction of agreement. Fix $s$. At most $d$ choices of $s'$ give the same polynomial. Each other polynomial agrees on at most $d$ arguments. Thus the row sum is at most $d+md/p$.

By Section 7, $\|W_i\|^2\le r+1$. The average form of (\*) gives

$$
\eta^2\le\left(\mathop{\mathrm{av}}_s\langle W_i,V_s\rangle\right)^2
                     \le(r+1)(d/m+d/p).                          \tag{7}
$$

The average over ambiguous points uses their indicator, with its denominator cleared. We never need a sum over all good polynomials.

**Choose one point** Since $(r+1)d/p\le\eta^2/2$, there are at most $2(r+1)d/\eta^2$ ambiguous points per word. Over all words the total is at most $2(r+1)^2d q^{30}<p$, using $r+1\le\ell+7$, $d\le16H$ and $p=q^{32}$. Choose $s$ outside their union. The bad sets we counted lie in the field itself.

**The decoder** Give it the predictor index $a$ and the $r+2$ field elements

$$
s,\ P_0(s),\ldots,P_r(s).
$$

At position $i$ search for the unique good word taking the supplied value at $s$. Return zero if there is no unique answer. This is a fixed rule independent of the row.

The description uses exactly $b$ bits. Now take a missed update for this decoder from Section 6. A successful predictor for the sign of that row would give a description reading it everywhere, a contradiction. This proves (6).

## An example with two genuine ambiguities

This example isolates the decoding calculation. We take two word slots and allow degree at most one over the field of size 64. Use threshold $1/2$. These smaller choices are just for this example. Consider the two rows

$$
P=(X,1),\qquad Q=(0,X).
$$

Their signs $h_P,h_Q$ are as in Section 7. Let the predictor be exactly halfway between them, $g=(h_P+h_Q)/2$. The decoder has no way to tell from $g$ alone which one we meant.

**Both readings are good** At each $x$, the two actual sign tables on $(y,u)$ have nonnegative overlap. Thus each has correlation at least $1/2$ with their mean. In each slot $i$ the words $P_i$ and $Q_i$ are both good.

**There is no third reading** If $z$ differs from both $P_i(x)$ and $Q_i(x)$, every table considered for $W_i(x,z)$ has overlap at most $1/64$ with each actual table. Two distinct polynomials of degree at most one in $y$ agree at most once. A third word in slot $i$ meets each of the two good words at most once in $x$. Its score is therefore at most

$$
\frac{2}{64}+\frac{62}{64}\frac1{64}<\frac12.
$$

**One point works twice** For the first slot the bad point is $0$, since $X$ and $0$ coincide there. For the second it is $1$, since $1$ and $X$ coincide there. Choose any $s\ne 0,1$. If we meant $P$, send the point $s$ and the values $(s,1)$. The first value excludes $0$ in the first slot. The second excludes $X$ in the other slot. All 62 remaining points work for both slots.

**Why the actual proof counts points** In this example we listed the two good words. With long words there is no such list available. A bad point still has a least competitor found by bounded search. Inequality (7) uses just these competitors, indexed by field elements.

### What is checked separately

The file `reading.goal` expresses the general argument with candidate rows and local arithmetic records. Two applications of (\*) bound the total number of errors. A common point then forces a successful edit of a row chosen to forbid it. The LK certificate proves this implication. To apply it here one must still supply the records from the field calculations. The script `records.py` checks them in this example.

## 9 One list for a whole menu

Let $B$ be the least integer with $B^3\ge 2H$. Set $w=3v$ and $t=B w^3$. For up to $3p^6$ given tests $F$ of $t$ bits, with values in $[-1,1]$ on a common short grid, we want a list $S$ of $p^3$ shifts that works for every test at once. We will arrange that translating the list by any word barely changes each average.

### Flatten one bit at a time

Begin with $S_0(\omega)=0^t$ for $\omega\in\mathbb K^3$. For each test put $A_j(y)=\mathop{\mathrm{av}}_{\omega}F(y\mathbin{\oplus}S_j(\omega))$. At stage $j<t$ apply (6) to both signs of the tables

$$
g_y(\omega)=\tfrac12\big(F(y\mathbin{\oplus}S_j(\omega))-F(y\mathbin{\oplus}S_j(\omega)\mathbin{\oplus}e_j)\big),
$$

where $e_j$ toggles bit $j$. Take $b=2t$. A predictor index specifies $y$, the test and one sign bit. Unused indices give zero. Choose the resulting sign $h_j$ and set bit $j$ of $S_{j+1}(\omega)$ to $(1-h_j(\omega))/2$, leaving the other bits unchanged. Direct expansion gives

$$
A_{j+1}(y)-\tfrac12\big(A_j(y)+A_j(y\mathbin{\oplus}e_j)\big)
        =\mathop{\mathrm{av}}_{\omega} g_y(\omega)h_j(\omega).
$$

For inputs differing only in the first $j$ bits, the scores $A_j$ differ by at most $2j\eta$. In the step match the old pairs by their $j$th bit. The half-sums differ by at most $2j\eta$ and the new errors together cost at most $2\eta$. Thus $S=S_t$ satisfies

$$
|\mathop{\mathrm{av}}_i F(y\mathbin{\oplus}S_i)-\mathop{\mathrm{av}}_i F(S_i)|\le 2t\eta=:\rho.
$$

Store the $t b(r+1)$ message bits. They fit by Section 11. The tests at a stage use only earlier messages, so bounded induction appends one message at a time. Evaluate the polynomials of Section 7 to read a list entry.

### Two consequences

**Compare lists** Suppose $S,T$ both work for $F$. Average $F(S_i\mathbin{\oplus}T_j)$ in both orders. Either inner average is within $\rho$ of its own list’s average at zero. Thus the two original averages differ by at most $2\rho$.

**Free selected bits** Choose $w$ positions. Place $a\in\{0,1\}^w$ there with zeros elsewhere, obtaining $m(a)$. Averaging $F(S_i\mathbin{\oplus}m(a))$ over $i,a$ changes the original average by at most $\rho$. For each fixed $i$ we now have all assignments on those positions, once each, and a fixed input everywhere else. This is the only uniform average over seed bits that we will need.

## 10 From a failed split to a prediction

**Positions** Write $i<N$ in base $B$ as $(a_i,b_i,c_i)$. Its seed positions are

$$
(x,a_i+b_i x+c_i x^2),\quad 0\le x<w,
        \qquad\text{in }[w]\times[Bw^2].
$$

Indeed $1+x+x^2\le(1+x)^2$. Two distinct rows share at most two positions. Three agreements would give a difference polynomial of degree at most two with three roots. Divide by $X-a$ at each root $a$, using signed differences of naturals.

**The list at a node** Choose one sign $h$ of $w$ bits for the entire menu and tree, as specified below. A seed generates bit $i$ by applying $h$ to the restriction to row $i$, with $+1$ meaning zero. At a prefix $\sigma$ of length $j<N$ fill the suffix in *reverse order*, starting with row zero at the last bit. For instance with three bits left the suffix is $(h_2,h_1,h_0)$. Revealing the next bit replaces $h_2$ by a constant and leaves rows 1 and 0 in place.

Each test now gives a function $F$ of the seed at this node and functions $G_0,G_1$ at the two children. Take the least successful list from Section 9 for all these functions together. Use the generated words at the node itself as its sample of $p^3$ completions. At a leaf repeat that leaf. Every child test has its own node’s sample value within $2\rho$ of its average on the parent’s seed list.

**Prediction** Suppose (2) fails for one test. Move both child averages to the parent list. Free the row of the newest generated bit by Section 9. These two changes cost at most $4\rho$ in total. Thus for some fixed outside bits the uniform average over that row of

$$
F-(G_0+G_1)/2
$$

has magnitude greater than $\theta-4\rho>\eta$. Each earlier row sees at most two variable positions. Record its output by a table of four truth values. Given these tables, the prefix, the test index and the level, evaluate the test with the new bit set to zero and one to get $A_0,A_1$. The displayed difference is $h(A_0-A_1)/2$. For one overall sign we get a predictor $g=\pm(A_0-A_1)/2$ with $\mathop{\mathrm{av}}g h>\eta$. It needs no call to $h$ once the tables have been supplied.

Apply (6) with $b=16H$ to these predictors. They need at most $4N$ table bits, $N$ prefix bits, $6v$ test bits, the level and a sign, within $b-(r+2)v$. The resulting $h$ makes such a prediction impossible. Fix it *before* choosing any short lists. This proves the sampling lemma.

## 11 Why the calculations are bounded

We give the coding details relevant to the modifications. The only assumed arithmetic background is the usual bounded graph of binary powers and its initial-segment laws in $I\Delta_0$ \[1,2\]. Every occurrence of a power with a variable exponent has an available term bound. A fixed multiple of $H$ bits fits under a fixed power of $2X$. Small integer roots use bounded search with fixed-degree comparisons.

**Short computations** A deterministic transition on $O(H^\beta)$ bits, $\beta<1$, can be iterated a fixed polynomial number of times in $H$. Record $m=\lfloor H^{(1-\beta)/2}\rfloor$ successive states, then $m$ boundary states of blocks of $m$ steps, and so on for a fixed number of levels. The last block can be shorter. Bounded induction constructs one record at each level, and the previous formula checks adjacent entries. This gives existence, uniqueness and the step equation. Short sums in this proof have small summands, and rational comparisons use cleared denominators. Reordering two short sums follows by the recurrence and induction.

**Field arithmetic** Start in $\mathbb F_2$ with $c=1$ outside the image of $a^2+a$. At size $q_0$ adjoin $T$ with $T^2=T+c$. For $a+bT\ne0$ the norm $a(a+b)+cb^2$ cannot vanish, by the choice of $c$. The coefficient of $T$ in $(a+bT)^2+(a+bT)$ is $b^2+b$, so $cT$ is missed in the new field. In the concatenated basis this is always the top bit. For a multiplication at twice the width, verify claims for $aa',ab',ba',bb'$ and $c(bb')$ at the smaller width. Each width-$v$ claim needs at most $v^3$ records by $1+5(v/2)^3\le v^3$. All records fit in $O(v^4)$ bits. Bounded induction on the widths proves existence and the field laws, with inverse given by conjugate divided by norm.

**Word polynomials** A coefficient string in Section 7 has at most $b+v$ bits. Evaluate by Horner’s rule with one field accumulator. The vectors in a maximum have $(r+1)v$ bits. We can choose one by bounded search for any $i,x,z$. We do not store the choices for all $z$. The individual scores have a common denominator obtained by multiplying the predictor denominator by $p^2$. The root bound for a coded polynomial is justified in Section 12.

**Uniformity** A least successful word, list or edited triple is selected by a bounded formula. A parameter such as the interval or a row label can remain free during this selection. The decoder for that test is fixed before the choice. The canonical values of $G$ at prefixes in Section 5 occur inside the next set of tests. Those tests are fixed before the second application of the sampling lemma. There are finitely many such stages. The induction on target levels uses one formula for all intervals, labels and levels. Its quantifiers range over codes of length $O(H)$.

**Numerical checks** Put $u=\lfloor\log_2H\rfloor\ge512$. Then $u\le\ell\le2(u+1)$, $w=3v=96\ell$ and $B\le3H^{1/3}$. Thus $t=B w^3$ satisfies $(\ell+14)v+3\le t$ and

$$
t\ell\le3\cdot96^3(2u+2)^4 H^{1/3}\le \sqrt H .
$$

For the last inequality raise the numerical factor to the sixth power. It is below $2^u$ at $u=512$ and grows by a factor at most $(514/513)^{24}<2$ per step. Since $r+1\le\ell+7$, the short case $b=2t$ leaves at least $t+6v+3$ predictor bits and uses $tb(r+1)\le2H(\ell+7)/\ell^2<H$ storage bits. The long case $b=16H$ leaves more than $11H$ predictor bits. Also $8t+1<q$, giving $\theta-4\rho>\eta$. Even $p^6=q^{192}$ is polynomial in $H$.

## How short is a short count?

Counting the pigeons over a whole interval is the very thing we set out to avoid. Several exact sums have nevertheless appeared in the proof. A useful dividing line is the following concrete result. It has its own primitive LK certificate.

**Exact prefix counts** For any $n,a$ put $j=\lfloor\log_2(n+1)\rfloor$. For every

$$
N\le(j+1)^{256}
$$

a bounded arithmetic formula with parameters gives a unique value $C(t)$ within a specified bound. It satisfies

$$
C(0)=0,\qquad C(t+1)=C(t)+\mathbf 1_{R(t,a)}\quad(t<N).
$$

There are no assumptions about $R$. All the parameters required to describe the counter are supplied by the theorem.

**The sample fits** Use $n+1=X$ for the $X$ of Section 1. The bit length $j+1$ is then precisely $H$. A sample of $p^3$ entries has length $q^{96}<H^{192}$. We can also average over a pair of samples by counting over one index at a time. An index for the entire menu fits in a short word. We never need to sum over all possible predictors.

**Weights** There is a companion result for a total single-valued graph of nonnegative weights. For $L=\lfloor\log_2Y\rfloor\ge2^{512}$ it allows length at most $L^{256}$ and weight at most $L^{65536}$. Take $Y=2X$ to get $L=H$. Signed sums use two nonnegative sums. The statement of the sampling lemma allows any fixed polynomial denominator. If a larger exponent is needed in a particular application, the general short computation argument on the preceding page still applies.

**Where the exponent comes from** The capacity proof chooses a parameter $r$ with $r^8\le L\le r^{16}$ and a block length $h\ge r^2$. The exact counter uses 2,048 nested levels. Its reach is enough since

$$
L^{256}\le r^{4096}\le h^{2048}.
$$

It also proves that the history records at one level fit in the available arithmetic bounds. To cover small inputs the unweighted proof pads the bit length using 512 squarings. The construction of this padding is included.

**What the certificate covers** See `padded.goal` and `weights.goal` in the source kit. These are separate derivations. The prefix-count proof takes 1,902,475 inferences and 142 bounded inductions. Applying it to the specific tables, proving their transitions and joining all the parts of this draft remains to be done in LK.

## 12 Keeping the whole sequence of folds

A sequence of $J$ full vertices might take far too much space. We must check directly that membership in the projected sets of Section 1 has a bounded definition. This is the last coding issue in the mathematical argument.

**What fits** Since $J\ell=\log_2A\le H+\ell$, all $J$ labels, each of $3k=48\ell$ bits, fit in $O(H)$ bits. So do the section choices. Guess those choices. With a fixed section sequence, apply each shear to untruncated polynomials over $\mathbb L$, starting with the two rows of the source point. Keep leading zeros in the partial block when first embedding the point.

If the starting row has $r_0$ bits, the pair after $i$ moves has degrees below

$$
m_i=\lceil r_0/k\rceil+i .
$$

A candidate pair at that step uses at most $2r_0+2k+2Jk=O(H)$ bits, since $k=16\ell$ and $J\ell\le H+\ell$. The ceiling matters when the initial block is partial. Reducing the pair to its current bit length gives the correct visible rows. Addition respects this reduction. A discarded bit in a partial coefficient can be multiplied by a slope only after a shift to the next whole block, which is already invisible. The affine constant is reduced in the same way.

**How to recognize an intermediate pair** For every $t\in\mathbb L$, evaluate the initial polynomials at $t$ and follow the same updates with $Z$ replaced by $t$. This takes two field elements of state and a step index. The formulas of Section 11 give the result at any time $i$. Accept a candidate pair if it has the stated degree bounds and agrees with these evaluations at every field element. Since $m_i<P$, uniqueness follows from the root bound. Existence follows by bounded induction on $i$, extending one correct pair by an ordinary coefficient update. Only one pair is needed as witness for that induction.

**Checking the discarded bits** At each step compare the guessed section with the top $\ell/2$ bits of each visible row immediately before the move. A correct prefix of choices extends by exactly the section read from the unique pair. Bounded induction gives a unique correct sequence. To test membership in a projected inverse image, quantify over a source point, an incident target in the interval, and such a section sequence. Check its final visible point against the requested output.

**Long coefficient words** In the root-bound argument here the candidate pair can have $O(H)$ bits, beyond the small-state convention in Section 11. For a known root, each requested quotient coefficient can still be computed with one field accumulator by descending through the given coefficients. Induction appends the quotient coefficients to one word of the original size. The identity can be checked coefficient by coefficient. A second bounded induction on the degree gives the root bound. Neither induction records all the intermediate polynomials.

**Conclusion of the draft** This supplies the bounded family for the induction in Section 1. The proof uses the same sign lemma at two scales. It needs no exact sum over a long seed and no iteration of a mixing walk. The claim here concerns doubling for the original free relation. It does not by itself give the stronger near-equality versions of counting in \[1\].

## 13 Where the savings come from

**One direction** In the earlier draft a section first moved in one coordinate and then in the other. The label used six field elements. Here it uses three, or $48\ell$ bits. Each projection increases the degree of the two polynomial rows by at most one. Every pair of sections has the same relative motion in distribution. We hold one averaged indicator fixed while revealing the other test, one block at a time.

**One sign lemma** Previously the short and long cases used different selection arguments. The tree observation, used twice, forces a decoder with $b$-bit descriptions to miss a row of $O(b\log(b+1))$ bits. Reading each word directly as coefficients lets us decode it via the sum of squares in Section 7. A single column of field values distinguishes every word. Only the short case stores all the bits. The long case answers an individual request from the description and its one edit.

**An optional refinement** The first application in Section 6 works whenever $2^r$ covers the desired row length. Repeating it a fixed number of times yields still shorter initial rows. For example, take $m=\lceil\log_2(r+1)\rceil$. A decoder admitting all edits for $m+1$ entries would give one for $r+1$ entries and hence the same contradiction. Each application introduces one new bounded formula. This reasoning does not allow an unbounded number of applications.

**Quadratic rows** The seed positions now lie on graphs of integer quadratics. Each previous output can be described by a table of four entries. The shorter row of the diagonal argument lets us store the short messages even with the resulting seed size.

**A common sample** At each node one list serves an entire menu and both child tests for every entry. This makes the score an actual sample average simultaneously for all products needed in a calculation. Linearity and the sum of squares are exact on this sample. Comparisons across menus or under changes of variables still cost a small error.

**The arithmetic issue** The argument never presumes a total operation that sums an arbitrary predicate on $[n]$. Section 6 reads rows one entry at a time. Section 2 reads trees one prefix at a time. All exact sums in the construction have polynomial length in the bit length $H$. Existences and comparisons involving these formulas still require bounded induction with the relation symbol.

Separate LK proofs cover the logarithmic row in Section 6 and the arithmetic of (\*) and the common point in Section 8, given local records of the sums. Constructing those records for our tests and assembling this route to doubling remain to be formalized.

### Sources and context

**\[1\]** coharuhi, *The relativized weak pigeonhole principle and unbounded primes*, revision 17, 16 December 2026. [Archived manuscript](revision-17/idelta0-primes-proof.md), Sections 1, 4–6 and 8–9.

**\[2\]** J. B. Paris, A. J. Wilkie and A. R. Woods, *Provability of the pigeonhole principle and the existence of infinitely many primes*, Journal of Symbolic Logic 53 (1988), 1235–1244.

**\[3\]** N. Nisan and A. Wigderson, *Hardness vs randomness*, Journal of Computer and System Sciences 49 (1994), 149–167.

**\[4\]** M. Sudan, L. Trevisan and S. Vadhan, *Pseudorandom generators without the XOR lemma*, Journal of Computer and System Sciences 62 (2001), 236–266.
