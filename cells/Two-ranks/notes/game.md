# A game for exact thresholds

Let $b\ge 1$ be a branching factor, $L>0$ a fixed even number. We have $b^L$ entries with nonnegative weights. The test on the weight of an entry can also be a relation admitting any values at most the true weight, provided the true weight itself is allowed. We want a formula saying that the sum is at least $m$. Use one quantifier per level and one positive copy of the test.

## Rules

A tape has values $a(0)=0,a(1),\ldots,a(b)$ below a bound $D$ strictly larger than the largest true total. Its total is $a(b)$. Its $j$th increment is $a(j+1)-a(j)$, allowed to be negative. The first player presents a tape with total at least $m$. The second player chooses an index and presents a new tape with total **strictly below** that increment, claiming to refute the first tape on the chosen child. The first player chooses a child of this tape and presents a tape with total **strictly above** the second player's increment. Continue in alternation. At a leaf the first player must give an allowed weight strictly above the second player's last challenged increment. The first player unable to make a legal move loses. Only comparisons of sums of natural numbers are needed.

If the claimed lower bound holds, the first player can start with the true prefix sums. Every legal challenge then has total less than the true sum of the children there. Hence the first player can choose some child where the increment on offer is too small, and present the true prefix sums there or the true weight at a leaf. Conversely if the claimed lower bound fails, the second player uses the true prefixes in exactly the same way. An increment that is too large permits a strict refutation. No allowed leaf weight can beat a true increment. This is an external induction on a fixed depth. Existence of all true short sums can be proved by the standard elementary short-tape construction.

## Literal implementation

In cells/game.py take the parameters of Section 8 of the paper, rounding $H$ down to a power of 16 so $4\mid h$. Use $b=H^{3/4}$, $D=p^8=H^{32}$, $X=2^H$. A tape is an arbitrary number $c<X$. Its low bits $c\bmod b$ select the child index of the preceding tape. Its $D$-digits at positions $1,\ldots,b$ give the values above. These two components can always be chosen independently since $b$ divides $D$ and $(b+1)32h<H$. One-digit queries use $D^i=p^{8i}$ and the direct rank graph. The first tape's extra index is ignored.

Use $L=12$ for $p^2$ entries, $16$ for $p^3$, and $32$ for $p^6$, padding with zeros. In the last case one index contains both the mask and the sample index. Each weight is a bit. The formula quantifies the tapes from outside to inside. At the end, give the first illegal move of the opponent, checking all earlier moves, or assert that all moves were legal and win at the leaf. The first move is always checked. All domains are nonempty, so appending the unused alternating quantifiers after an illegal move changes no truth value. To find the leaf position, read the low bits of the tape moves from the second onward as the high-to-low base-$b$ digits and append the last explicitly chosen digit. This selects exactly the challenged entry.

These are threshold games for the outer induction formulas. The semantic reduction to exact short sums is on paper. The conditional implication containing the game is checked. No rule for games or sums is added to the calculus.

## Odd numbers of tapes

The versions `light`, `shallow`, `square` and `pair` use `cells/low.py`. Now $b=K$, and each move is bounded by $X^{1024}$. It needs at most $(K+1)32h\le 9H$ bits since $4hK\le H$. An index for a child still fits in the unused zeroth place. There are nine tapes when summing over $p^2$ entries, or thirteen when summing over $p^3$. Indeed $K>H/(8h)$ and $H\ge (8h)^{13}$ for $h\ge512$, by induction on $h$ using the growth ratio. Thus $K^9>H^8$ and $K^{13}>H^{12}$.

The last tape now belongs to the first player. For **every** last child the first player must supply an allowed weight at least the last increment, with equality allowed. The true tape makes this possible. When that last tape overclaims, some increment exceeds the true weight and this child defeats the claim. In the fixed formula the stopping index is either the first illegal move of the second player or the number of tapes, which is itself odd.

The tests exhaust two-level and three-level binary games with small radices. They check the mathematical inequalities on those finite examples. They do not prove the semantic equivalence of the formula for arbitrary parameters.
