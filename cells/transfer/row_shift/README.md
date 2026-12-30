# One short shift for a whole quadratic row

Let $U=p^3$, $P=p^2$, $L=p^4$, $T=dw^3$, $Y=2^T$. The position $(t,v)$ is numbered $dw^2t+v$. Fix the quadratic row $A$ and an input $x$ for the long comparison. There is a shift $y<Y$ whose set bits are precisely

$$
 \{dw^2 t + A(t): t<w \text{ and bit }t\text{ of }x\text{ is one}\}.
$$

The [statement](statement.goal) checks what this shift does to the two evaluations. The construction packs the displayed bits by bounded induction. If a position of another row $B$ has the same number as one of these positions, uniqueness of quotient and remainder gives the same $t$ and $B(t)=A(t)$. The quadratic design bound puts both remainders below $dw^2$.

At sample index $u<P$, the seed on the short side has bit $\gamma_a(u)$ at position $a$ before the shift. Take those **same bits** as the background for the long test. Shifting the whole seed by $y$ therefore has the same effect as toggling row $A$ by $x$. One $y$ works for every $u<P$ and every $f<L$. This is the order of quantifiers needed to compare the two lists of prefix counts.

## Switching the output bit

Let $i$ be the index of $A$. Suppose $F_f(z)\to F_g(z')$ whenever $z'$ toggles bit $i$ of $z$. If $F_f$ accepts the generated word with that bit flipped, then $F_g$ accepts the unflipped word. To prove this with bounded graphs, the derivation constructs $z'$ by the binary digit lemma and checks every output position. It does not assume the existence of the flipped word.

## Replay

Run `bash cells/transfer/row_shift/literal.sh` for the [fully expanded strict proof](strict.txt). The checker reads 1,371,077 inferences, 17 inductions, 734,830,893 sequent tokens and 299,907,758 rule argument tokens. The input is a compressed [one-use set tree](tree.txt), with 65,127 inferences.

Run `bash cells/transfer/replay.sh row_shift` to regenerate the original 190,432 strict steps. Trimming gives 88,529 [strict](padded-strict.txt) or 37,521 [set](padded-set.txt) steps. Maximum depths are 39 overall and 24 in induction matrices. The [audit](../audit_row_shift.py) reconstructs the common grid, both tests and the single-bit change.
