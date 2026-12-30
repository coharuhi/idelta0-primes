# Extending a mask by one position

The [statement](statement.goal) checks the empty prefix and both single-bit cases for a Boolean test on $H$-bit words. Write $X=2^H$ using the least logarithm witness. A window starts at $jD$. For a mask $a$ the prefix of length $t$ toggles position $d$ if some $b<t$ has $d=jD+b$ and bit $b$ of the mask is one. The mask digit uses the same bounded quotient test as the seed codes. The statement even allows a general upper bound on the places searched for a mask digit.

The masked test asks for an output word below $X$ whose bits at every position are obtained by those toggles and on which the stage predicate holds.

* At zero, use the original word and the binary separation lemma.
* If bit $t$ of the mask is zero, the test is unchanged at $t+1$.
* Otherwise, if the input words differ by flipping position $jD+t$, the test at $t$ on the first input agrees with the test at $t+1$ on the second. A witness for the resulting word works in both directions. The implication is stated for any two inputs satisfying the flip relation. In the [application](../windowed/README.md) the position is proved to be below $H$.

## Replay

Run `bash cells/transfer/windows/literal.sh`. The [literal strict proof](strict.txt) checks 792,835 inferences, 11 inductions, 323,703,028 sequent tokens and 147,979,529 argument tokens. Its [one-use set input](tree.txt) checks 39,730 steps.

Run `bash cells/transfer/replay.sh windows` to regenerate the original 181,718 strict steps, with [independent statement reconstruction](../audit_windows.py). Trimming gives 67,650 [strict](padded-strict.txt) or 23,913 [set](padded-set.txt) steps. Maximum depths are 30 overall and 24 in induction matrices.
