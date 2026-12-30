# From toggling bits to prescribing the window

Fix a word $x$ and a window starting at $jD$. We have two ways to specify a new word $y$.

* Toggle the bits of $x$ selected by a mask $a$.
* Prescribe the contents of the window using a number $b$ and leave every outside bit unchanged.

Both descriptions read a numerical bit at the position specified by the [layout](../layout/README.md). Write $X=2^H$ and $N=2^w$, using the least logarithm witnesses. The [statement](statement.goal) assumes $w=D+r$ and $r\le D$. For $jD+w\le H$ it proves

$$
\exists m<N\ \forall a,b<N\quad
 b=a\mathbin{\mathrm{xor}}m\ \Longrightarrow\
 \forall y<X\ (\mathrm{Toggle}(a,x,y)\to\mathrm{Prescribe}(b,x,y)).
$$

The first order uses the XOR relation from $a$ to $b$. The second order uses it from $b$ to $a$ for the reverse count comparison. The proof also gives existence of a toggled word for the second order.

To choose $m$, store the old contents of the window in numerical order. Uniqueness of the physical position for a given bit makes this encoding agree with $x$. At each physical position the two toggles then cancel. Outside the window the mask is inactive. This uses only binary coding and the two position maps. There is no assumption about test predicates or counting.

## Replay

Run `bash cells/transfer/placement/literal.sh` to check the [fully expanded strict proof](strict.txt). Its 2,249,442 inferences include 18 bounded inductions, 1,077,588,833 sequent tokens and 448,078,086 rule argument tokens. The [one-use set input](tree.txt) has 70,243 steps. This proof includes the needed position laws.

Run `bash cells/transfer/replay.sh placement` to regenerate the original 223,793 steps and [reconstruct the statement](../audit_placement.py). The trimmed sizes are 91,416 [strict](padded-strict.txt) and 37,962 [set](padded-set.txt) steps. The maximum depths are 31 overall and 24 in induction matrices.
