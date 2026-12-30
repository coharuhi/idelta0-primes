# The ambient length exists for every input

[Statement](statement.goal) · [Generator](../ambient.py) · [Audit](../audit_ambient.py)

For each $n$, put $m=\lfloor\log_2(n+1)\rfloor$. The proof constructs $e\ge64$, $H=2^{6e}$ and $X=2^H$ with $H\ge2^{256}$ and $64(m+3)\le H$. It uses the [least-positive-logarithm formulas](../place_bounds/README.md) throughout.

Why can the proof produce $X$? Let $k=\lfloor\log_2(m+3)\rfloor$. A place at index $m+3$ is available by three doublings from $2^m$. As $2^k\le m+3$, this gives a place at index $2^k$. Each time we replace $k$ by $k+1$, squaring the outer witness doubles its index. The proof composes this implication a fixed 384 times. It then restricts the result to $6e$ where $e=\lfloor k/6\rfloor+64$.

There is no induction on an unbounded existence assertion. The construction gives the ambient size required for the short counts. It does not construct the reader tables. Run `bash cells/transfer/replay.sh ambient` for 219,152 raw inferences with 31 bounded inductions.
