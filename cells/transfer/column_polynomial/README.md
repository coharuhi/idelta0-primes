# Interpolation for canonical columns

[Statement](statement.goal) · [Generator](../column_polynomial.py) · [Audit](../audit_column_polynomial.py)

A column has one field digit at each position from zero through $m$. Pad with zeros to the common vector length. The reader accepts a code only if it is the least positive representative of those digits and its Horner evaluation agrees bit for bit with the indicated block of the slice.

For two distinct codes there is a single nonzero polynomial of degree at most $d$ covering every point where both pass on the same block, provided $m\le d$ and the vector has at least $m+1$ slots. If both are canonical, equality of all coefficients would contradict minimality of the larger code. The [difference polynomial](../root_cover/README.md) therefore works. If either fails the canonicality test, the constant one works. This proves the premise used to count [distinct ranks](../rank_roots/README.md) under the stated field and size hypotheses.

Run `bash cells/transfer/replay.sh column_polynomial` for 282,538 inferences and 84 bounded inductions.
