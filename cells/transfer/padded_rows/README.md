# Padding an arbitrary relation on 2n inputs

[Statement](statement.goal) · [Independent formula reconstruction](../audit_padded_rows.py) · [Generator](../padded_rows.py)

Suppose $n>0$, $M+2n\le 2N$ and the binary relation $R$ gives every $i<2n$ a hole $h<n$, with distinct inputs having disjoint sets of holes. No choice of a single output is made.

Use every complete block and the remaining partial block in the same way. For $x=2nb+i$, $i<2n$, take all $y=nb+h$ with $h<n$ and $R(i,h)$. For $x<M$ we have $2(nb+n)\le M+2n\le 2N$, so each such $y$ is below $N$. Conversely, if two rows share $y$, uniqueness of quotient and remainder gives the same block and the same original hole. Disjointness gives the same original input.

Run `bash cells/transfer/replay.sh padded_rows` to regenerate the proof or `bash cells/transfer/padded_rows/literal.sh` for the [fully expanded strict replay](strict.txt) of 2,055 inferences including one bounded induction. This is the padding implication, a step toward the moving-digit theorem.
