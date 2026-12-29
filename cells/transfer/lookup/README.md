# A four-bit table for each neighbouring output

[External goal](statement.goal) · [Proof](../lookup.py) · [Audit](../audit.py) · [Literal strict tree](strict.xz) · [Check result](strict.txt)

Fix two rows of the [quadratic design](../README.md#two-positions-cover-all-intersections) with different indices. Free the bits of the first row and fix the other seed bits. Section 5 of [the paper](../../Moving-digit/Moving-digit.pdf) uses four bits to describe the second output as a function of the free row. The positions of the two arguments can be fixed from the two rows.

## The exact statement

Take $w>0$ and arbitrary triples $A,B$. Write $A(t)=A_0+t(A_1+tA_2)$ and similarly for $B$. Suppose $A(d)\ne B(d)$. Let $n$ bound the possible assignments to the free bits. We need no assumption on $n$. With the binary relation $R$ put

$$
 X(x,t)=R(x,t),\qquad Y(x,t)=R(n+x,t),\qquad O(x)=R(2n,x).
$$

For all $x,y<n$ assume the following two properties of the free row $X$, the neighbouring row $Y$ and its output $O$.

* For any $t<w$, if $A(t)=B(t)\Rightarrow(X(x,t)\leftrightarrow X(y,t))$, then $Y(x,t)\leftrightarrow Y(y,t)$. This requires the other row to be fixed outside the intersection.
* If $Y(x,t)\leftrightarrow Y(y,t)$ for every $t<w$, then $O(y)\Rightarrow O(x)$.

The conclusion gives **two positions** $a,b<w$ and **one code** $c<16$. The code admits a decomposition

$$
 c=2(2(2v_3+v_2)+v_1)+v_0,\qquad v_i<2.
$$

For every such decomposition and every $x<n$, let $i$ be the bit at $a$ plus twice the bit at $b$ in $X(x,\cdot)$. Then $v_i=1$ exactly when $O(x)$ holds. The formula spells this out as four implications.

## How the proof works

It derives the two covering positions by the three-point argument inside this proof. For each of the four patterns take bit one if some assignment with that pattern has positive output. Otherwise take zero. Agreement on the two positions gives agreement on the entire neighbouring row, so one positive output suffices for every assignment having that pattern. Repeated positions and patterns that never occur cause no difficulty.

The proof bounds the packed integer by 16 and uses uniqueness of quotient and remainder three times to handle arbitrary decodings. The positions are obtained before the four pattern tests. To complete the application one still has to define a uniform choice of positions, verify the local hypotheses for the actual seed construction, and pack the tables for all the other outputs in the menu.

## Replay

From the checkout root run `bash cells/transfer/check.sh`. With every formula written out and every premise used once, this tree has 18,049 strict inferences, one bounded induction, 1,619,311 sequent symbols and 662,067 rule argument symbols. The audit reconstructs the target in both text and literal syntax.
