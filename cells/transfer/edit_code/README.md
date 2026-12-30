# A single positive candidate for all dyadic slots

[Statement](statement.goal) · [Generator](../edit_code.py) · [Audit](../audit_edit_code.py)

Let $L=2^m$ and $U=2^d$. For every binary relation $R$, if $0<b$ and $b(m+1)<d$, there is one $0<a<U$ such that at every accepted slot $h\le L$ the block of $b$ bits starting at $b\log_2 h$ agrees with $R(h,i)$ for $i<b$.

The proof finds the [slot exponent](../edit_places/README.md), packs the bits by bounded induction and sets the next unused bit to one. This reserves candidate zero for the scoring construction. Uniqueness of quotient and remainder prevents any other block from changing a requested bit.

Run `bash cells/transfer/replay.sh edit_code` for 170,998 raw inferences and 31 bounded inductions.
