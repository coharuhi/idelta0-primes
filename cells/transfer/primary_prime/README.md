# An irreducible in the required band

Run `bash cells/transfer/replay.sh primary_prime` from the repository root.
The strict checker accepted 4,218,997 inferences, including 1,000 bounded inductions.
The [audit](../audit_primary_prime.py) checks the [size hypotheses and conclusion](statement.goal).

Write $m=H^4=2^v$, with $2<H$ and $v\le H$. Then some code in $[m,2m)$
is an irreducible polynomial over the binary field.

The [proof](../primary_prime.py) starts with [at least $m$ primary labels](../primary_mass/README.md).
In the absence of an irreducible in the band, the supporting prime $p$ of
each such label is proper, so $p<2H^2$. The bit position $i$ has an
exponent $a<v$. Assign the label the number $Hp+a$.

Division by $H$ recovers $p$ and $a$. The exponent determines the bit position
and [primary uniqueness](../primary_facts/README.md) determines the polynomial
from its supporting prime and the fixed degree. Thus a repeated number would be
the same matrix position. The primitive occupied-label estimate bounds the
number of positions by $2H^3$, strictly less than $m$.
