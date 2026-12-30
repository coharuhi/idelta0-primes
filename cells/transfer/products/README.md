# Projected products and high-bit labels

[Statement](statement.goal) · [Generator](../products.py) · [Statement audit](../audit_products.py)

Let $q=2^r$ and $B=2^k$. For an evaluation $a$ and multiplier $u$ take the least marked product below $p$. Add its low $r$ bits to a digit by exclusive or. For two evaluations $a,b$, use the next $k$ bits of the exclusive or of the two products as a label below $B$.

Assume products exist and that for $a\ne b$ the first $r+k$ bits of the product difference determine the multiplier. This latter condition is the cancellation property needed of the field implementation. The proof constructs a reading and a label, proves that reading is a permutation of the digit, and proves that two multipliers with the same label and agreeing readings of the same two input digits coincide. Equality of readings fixes the low product difference. Equality of labels fixes the remaining bits.

Run `bash cells/transfer/replay.sh products` for the statement audit and the raw proof with 201,619 inferences and 36 bounded inductions.
