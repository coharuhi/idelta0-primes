# Sizes for the two readers

[Statement](statement.goal) · [Generator](../reader_sizes.py) · [Audit](../audit_reader_sizes.py)

The long reader has $X^8$ states and uses the dyadic limit $16H$. The short reader has $2P^3Y$ states, where $P=H^8$ and $Y=2^T$ for the short seed length $T$. It needs $1+2w+T<H$ bits and uses the dyadic limit $H$. This proof supplies both logarithms and bounds the arithmetic addresses for the public tests and short and long tables by $X^{16}$. These are size estimates, with no assertion about the contents of the tables.

Run `bash cells/transfer/replay.sh reader_sizes` for 183,365 raw inferences and 31 bounded inductions.
