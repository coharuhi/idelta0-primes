# Projected products in a binary field

[Statement](statement.goal) · [Generator](../field_laws.py) · [Audit](../audit_field_laws.py)

Assume the relational field axioms in characteristic two on $p=2^{r+k}$ elements, with addition given by bitwise XOR. If $a\ne b$ and the differences of $au,bu$ and $av,bv$ agree in every bit, the sums agree by bit separation. Distributivity gives $(a+b)u=(a+b)v$, hence $u=v$. The proof also derives totality of the product graph from that of field multiplication.

This supplies both premises of the [projected product proof](../products/README.md) for a field with these laws. Existence of the field remains open in this translation.

Run `bash cells/transfer/replay.sh field_laws` for 162,132 inferences and 23 bounded inductions.
