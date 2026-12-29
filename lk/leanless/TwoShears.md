# Mixing by two binary shears

**Status, 28 December 2026.** This is a proposed mathematical replacement for the walk in §§7–8 of the [WPHP draft](../../idelta0-primes-proof.md). The argument below assumes the averaging trees of §6. It is designed to work in $I\Delta_0(R)$. The complete change of proof has yet to be emitted in primitive LK. Small finite tests are in `shear_test.py`.

## Idea

Write the bits of a point in two rows, $x$ and $y$. Average over operations adding a shifted combination of $y$ to $x$. A function invariant under these operations has little correlation with a bet on the next $x$ bit, even if the bet can see the entire previous prefix. A second average exchanges the roles of the rows. To compare two invariant functions, reveal the bits one by one. One of the two functions is insensitive, in the preceding sense, at each reveal.

The cancellation uses the **last shift where two masks differ**. It supplies a single bit that reverses just one of two bets. This gives a direct estimate in terms of mask length. We need no spectral gap estimate or iteration of a lazy walk.

## 1. Two actions

Use $r$ bits per row with $N=2r$. Reveal in the order
$y_0,x_0,\ldots,y_{r-1},x_{r-1}$. Index zero is the first bit to be discarded on shortening. View a row $x$ as the polynomial $\sum_{i<r}x_i Z^{r-1-i}$ over the binary field, reduced modulo $Z^r$. Use $k$-bit parameters $a=(a_1,\ldots,a_k)$ and $b=(b_0,\ldots,b_{k-1})$. Write
$$
 A=\sum_{d=1}^k a_d Z^d,\qquad B=\sum_{d=0}^{k-1}b_d Z^d.
$$
Define the involutions and their averaging operators by
$$
 S_{a,b}(x,y)=(x+Ay+B,y),\quad
 T_{a,b}(x,y)=(x,y+Ax+B),\qquad
 Pf=\mathop{\rm av}_{a,b} f\circ S_{a,b},\quad
 Qf=\mathop{\rm av}_{a,b} f\circ T_{a,b}.
$$
Each average has $2^{2k}$ terms. In the application $k=O(\log H)$ so these are exact short sums. In each family, composition is XOR on the two parameters. Thus $Pf$ is exactly $S$-invariant and $Qf$ exactly $T$-invariant. Lowering $r$ simply reduces the polynomials, including $B$. Even at $r<k$ the definition works. A label may then specify the same action as another label.

## 2. An odd prefix test

Let $h$ take values in $[-1,1]$, depend only on the prefix through $x_i$, and change sign on flipping $x_i$. For ordinary uniform mean $M$,
$$
                       M((Ph)^2)\le 2^{-k}.
$$

If $i+k\ge r$, toggle $b_{r-1-i}$. This flips $x_i$ alone and proves $Ph=0$ pointwise.

Otherwise expand the square. For $a\ne a'$ let $d$ be the largest index with $a_d\ne a'_d$. Let $e$ be the word with a single one at $i+d$. Translate the input by the fixed vector $(Ae,e)$. In the first image, $x$ stays fixed and the change to $y$ is beyond the observed prefix. In the second image the change to $x$ is $(A+A')e$. Its first nonzero bit is $i$, since a shift by $s$ moves the bit at $i+d$ to $i+d-s$. Consequently
$$
           h(S_{a,b} z)\,h(S_{a',b'} z)
$$
reverses sign. All these off-diagonal terms average to zero. The pairs with $a=a'$ have fraction $2^{-k}$ and each term is at most one. For a test ending at $y_i$, use $Q$ and interchange the rows. The bit $x_{i+d}$ is then also beyond the observed prefix.

## 3. Revealing the rows

Suppose $U,V$ have values in $[0,1]$, $U$ is $S$-invariant and $V$ is $T$-invariant. At a prefix of $j$ bits denote their conditional averages by $U_j,V_j$ and set $C_j=M(U_j V_j)$. At an $x_i$ reveal put $h=V_{j+1}-V_j$. This is an odd prefix test. Averaging over the unrevealed bits and using invariance gives
$$
 C_{j+1}-C_j=M(Uh)=M(U\,Ph).
$$
The absolute value is at most $2^{-k/2}$ by the square bound. At a $y_i$ reveal use $h=U_{j+1}-U_j$ and $V$ instead. Hence
$$
                |M(UV)-M(U)M(V)|\le N 2^{-k/2}.
$$

For arbitrary sets with indicators $f,g$, the desired independent two-shear intersection average is $M((PQ f)(PQ g))$. Put $U=PQ f$ and $V=Q g$. Because $U$ is $S$-invariant, $M(U\,PV)=M(UV)$. The preceding estimate applies. Both means are preserved. In particular **only one application of each averaging operator to each input** is required.

## 4. Explicit errors with bounded averaging trees

Fix the reveal order above. A prefix of $j$ revealed bits corresponds to a node averaging the other $N-j$ bits. Suppose each needed test has a tree with one-step error at most $\theta$, and write $e=N\theta$. Use $M(f)$ for the chosen root. We use $[0,1]$-valued trees for nonnegative tests bounded by one. All signed tests below have magnitude at most one. For rational grids the signed averages of positive and negative threshold predicates give such trees at step error at most twice the indicator error, with exact leaves and common short denominators. Use the same family of tree formulas whenever a parameter such as $j$ varies.

The following bookkeeping follows by bounded induction on tree height.

* An exact linear inequality at all leaves passes to the roots with an additive cost at most $e$ times the sum of absolute coefficients. A constant on the right can use the exact constant tree. This also applies to a normalized short sum of a uniform family. In an exact equality use both inequalities.
* A translate by a fixed XOR mask permutes child pairs through the tree. A test odd under this translation has root of magnitude at most $e$ by adding the tree to its translate. A conditional toggle of one bit, controlled by the other bits, preserves each pair as a set. Adding each tree to its bit-flipped copy and comparing the pair sums costs $2e$ on the roots. A shear is at most $r$ such toggles, so its cost is at most $2re$. Use the bounded formula that performs only a specified prefix of the row updates.
* If $W$ depends on the first $j$ bits and $|W|\le1$, then $|M(UW)-M(U_j W)|\le5e$. At a fixed prefix the first tree is within $2e$ of $U_j W$ by comparing leaf values with $W$ fixed. The second is within $e$ of the same number. Propagating the comparison back to the root costs a further $2e$.

For an odd prefix test the square expansion from §2 now gives
$$
                   M((Ph)^2)\le 2^{-k}+3e.
$$
Indeed the distinct-slope terms cost at most $e$ apiece, and comparing the expanded square with its short average of products costs $2e$. The equal-slope terms have roots at most one. In the boundary case the square has zero leaves.

Let $k$ be even and put $L=2^{k/2}$. The pointwise inequalities $\pm 2L\,UPh\le1+L^2(Ph)^2$ imply
$$
             |M(UPh)|\le L^{-1}+(2L+1)e.
$$
Since $U$ is invariant, comparing $Uh$ with $UPh$ costs at most $(2r+2)e$ by averaging the individual changes of variables.

At an $x_i$ reveal take the **exactly odd** test
$$
 h(z)=\tfrac12\big(V_{j+1}(z)-V_{j+1}(z\oplus e_{x_i})\big).
$$
It differs from $V_{j+1}-V_j$ by at most $\theta$. The two conditional comparisons for $C_{j+1}$ and $C_j$ cost $10e$, and the linear comparison with $M(Uh)$ costs $3e+\theta$. Thus, for $N\ge1$,
$$
 |C_{j+1}-C_j|\le L^{-1}+(2r+2L+17)e.
$$
The same bound holds at the other reveals. At $j=0$ the two values are constant, so their product tree costs at most $e$. At $j=N$ use the chosen tree for $UV$. Bounded induction on $j$ gives
$$
 |M(UV)-M(U)M(V)|\le N/L+[N(2r+2L+17)+1]e.
$$
Passing the short intersection average through its tree costs $2e$. Removing the redundant $P$ on the second factor costs $(2r+2)e$. Moving the two means back to $f,g$ costs at most $3(2r+2)e$, since all their values are in $[0,1]$. A common upper bound for the final error is therefore
$$
                N/L+[N(2r+2L+17)+8r+11]e.                 \tag{1}
$$
This avoids any comparison of a relative error against the true mass of a sparse set.

## 5. All sections from a short label

Take $q=2^\ell$ with $\ell$ even. The two shears together need $w=4k$ bits. Supply two independent uniform words $a$ of length $w+\ell-1$ and $b$ of length $w$. For section $c<q$ the word at bit $i<w$ is
$$
          L_c(i)=b_i+\sum_{j<\ell}c_j a_{i+j}
$$
over the binary field. For any two different sections $c,d$, the two words are independent and uniform. For prescribed outputs, take the largest differing position $j_*$. Fix all $a$ bits outside $[j_*,j_*+w)$. The output differences at positions $i=0,\ldots,w-1$ now determine the missing bits in order. The coefficient of $a_{i+j_*}$ is one, and any other needed bit is already known. The first output determines $b$. This is an explicit bijection with $2^{\ell-1}$ choices of the spare bits, justified by bounded induction. Only the short sums of §1.1 are used.

For a section $B_c$, use $PQ\mathbf1_{B_c}$ as the average of membership tests. With this convention the actual moved section is the image by $S_{a_c,b_c}\circ T_{a'_c,b'_c}$, since its indicator at $z$ is evaluated at $T_{a'_c,b'_c} S_{a_c,b_c}z$. Here the four masks are consecutive pieces of $L_c$. Pairwise independence makes (1) apply to the mean intersection at each distinct pair of sections.

**Compositions.** At each step read the first $\ell$ bits as the section and discard them, with $\ell/2$ digits from each row. Then apply the two indicated shears to the rest. The two row operations commute with reducing modulo a smaller power of $Z$. Across $J$ steps both the sequence of labels and the sequence of sections fit in $O(J\ell)$ bits when $k=O(\ell)$. For clarity, an input and a label sequence determine a section sequence. A witness for that sequence guesses the sections and checks the discarded block at every step. Existence and uniqueness follow by bounded induction on the number of steps. A prescribed sequence can be evaluated without any sequence of full vertices, as follows.

Perform the operations without truncating. At each step the degree rises by at most $2k$, so after $J$ steps it stays below $r_{\rm start}+2kJ+1$. As in §8.1 of the draft, group coefficients in columns modulo a power of two $v$ with $2^v$ greater than that degree bound plus one. For each field element $t$ in the binary field of size $2^v$, keep the $v$ column evaluations in each lane. Multiplying by $Z^d$ moves column $i$ to $(i+d)\bmod v$ and multiplies its value by $t^{\lfloor(i+d)/v\rfloor}$. Sum the selected terms and the columns of the additive word $B$. Each transition uses only $O(v^2)$ state bits with the parameters fixed, so short iteration applies. A guessed pair of binary words for a given step is correct exactly when all these evaluations agree. Each column has a code in $O(r_{\rm start}+2kJ+v)$ bits, so the polynomial agreement lemma of the draft gives uniqueness. Existence follows by extending a valid pair by one ordinary word update and verifying the column formula. The degree bound at time $i$ is part of that induction. Reduction at the current length gives the required visible state. In particular one does not quantify over sequences of unboundedly many full vertices.

## 6. A uniform choice of constants for doubling

Assume a collision-free total relation from $[2n]$ to $[n]$. Select the least related output $f(x)$ by bounded minimization. Let $H$ be the bit length scale of §1, enlarged by a fixed constant if necessary. Let $q=4^u$ be the smallest such power with $q\ge\max(65536,H)$ and take $H$ large enough to dominate the bit length of $4n$. Put
$$
 R_*=q^J\ge4n\quad\text{with }J\text{ least},\qquad
 D=q^6,\quad \ell=2u,\quad k=32\ell,\quad L=q^{16}.
$$
In particular $R_*<4nq$ and $J\le q$. These powers exist by the initial segment of the binary powers through $4n$ followed by one multiplication by $q$. The cubes at levels $0\le j\le J$ have sizes $Dq^j$, so their bit lengths $N$ are at most $q^2$. All label lengths together are at most $257\ell J$, a fixed multiple of the bit length of $R_*$. Take the one-step error on the grids in §4 at most $q^{-42}$, so $e\le q^{-40}$. The indicator supply at precision $q^{-44}$ suffices after threshold decomposition. Then (1) is at most $q^{-13}$. Counts over the entire label space have fewer than $q^{257}$ terms. In the previous cleared walk construction the label space had size $q^{131072}$.

**Padding.** On $[R_*)$ define
$$
 g(2na+s)=na+f(s),\qquad 0\le s<2n.
$$
This is injective by division with remainder and has range in $[3R_*/4)$, since $na<R_*/2$ and $n\le R_*/4$. Embed the source as the initial segment of $[D R_*)$. This simple padding will let us use a single bound depending on the level alone.

**One step.** Split a set $B$ in a cube of size $Dq^{j+1}$ into its $q$ sections in the next smaller cube. Suppose every allowed projection has mean at most $t\le 2/D$. Write $p_c$ for the mean of a section. A fixed move preserves its mean within $4r e$ by the toggle comparison. Since every moved section is contained in the projected image, $p_c\le t+(4r+2)e\le 3/D$.

Pointwise the sum of the moved indicators is bounded by the indicator of their union plus the sum of the ordered distinct-pair intersections. For a fixed label this costs at most $(1+q+q^2)e$ on roots. Average over labels. Use (1) and pairwise independence to bound each mean intersection by $p_c p_d+q^{-13}$. Comparing section means with the large mean costs at most $2q e$ after multiplying the latter by $q$, by comparing the large tree below each revealed prefix with the small tree and then comparing the top $\ell$ levels. We get
$$
 q M(B)\le t+q^2(9/D^2+q^{-13})
       +(4rq+1+3q+q^2)e \le t+q^{-9}.                \tag{2}
$$
No true mean over the large cube is used here.

**Induction.** Use the same bounded family of indicator trees for the images of inverse sets in every projection, for all levels, block positions and label sequences, as in §9 of the draft. For an aligned target block of width $q^j$ use the assertion that every projected inverse set at that level has mean at most
$$
                          t_j=D^{-1}+(2j+1)q^{-9}.
$$
At level zero the set is empty or a point. Comparing with the exact point tree costs at most $e$. For the step, split the block into $q$ blocks of equal width. Every next projection of the inverse set of any child is covered by the induction hypothesis. By (2), its mean before that projection is at most $(t_j+q^{-9})/q$. The parent is the union. Adding the bounds costs $(q+1)e\le q^{-9}$, giving $t_{j+1}$. All endpoints are bounded by $R_*$. The estimate $t_j\le2/D$ follows from $J\le q$.

At the root only the first $3q/4$ children are needed. All of $[R_*)$ lies in their preimage under $g$. Its mean is at least $1/D-e$ by the exact initial segment tree. Applying (2) to these children, with the identity as the current projection, yields
$$
 \frac1D-e\le \frac34\left(\frac1D+2Jq^{-9}\right)+(q+1)e.
$$
This contradicts $J\le q$, $D=q^6$ and $q\ge65536$.

All large sums used here are means provided by bounded averaging trees. The other sums are over polynomially many indices in $H$. This is a route for the free-relation doubling statement. It discards the extra precision needed for the stronger quantitative result in the draft.
