# The primary-divisor row count equals degree

Run `bash cells/transfer/replay.sh primary_rows` from the repository root.
The strict checker accepted 3,033,218 inferences, including 730 bounded inductions.
The [audit](../audit_primary_rows.py) checks the [statement](statement.goal),
including the counter laws and their indicator.

The [proof](../primary_rows.py) uses the [arithmetic incidence lemmas](../primary_facts/README.md).
For every nonzero polynomial $g<2m$ with leading monomial $k$, the count $r$
of marked positions in its row satisfies $2^r=k$. Here $m=H^4$ is a binary place.

1. The count of dyadic places strictly below $2^a$ is $a$. A successor step
   counts the old endpoint once, with no further hits before the next endpoint.
2. When a prime factor is removed, compare the two prefixes before the
   translated block, through the block, and after it. Their final difference
   counts the dyadic places below the leading monomial of that prime.
3. Strong induction on the polynomial code gives the result. The base row
   for the unit is empty, and multiplication of leading monomials adds exponents.

Both counts use the ordinary primitive prefix construction.
