# The polynomial incidence matrix

Run `bash cells/transfer/replay.sh primary_facts` from the repository root.
The strict checker accepted 2,337,650 inferences, including 579 bounded inductions.
The [generator](../primary_facts.py) links ordinary LK proofs of binary polynomial
arithmetic. The [audit](../audit_primary_facts.py) reconstructs the [goal](statement.goal).

A row represents a polynomial $g$. Column $mf+i$ records whether $f$ divides $g$,
where $f$ is primary for a prime $p$ and $i$ is a power of two with $2i\le p$.

* The unit has an empty row. Removing a prime factor removes exactly a translated
  interval of dyadic places. The endpoint is the leading monomial of that prime.
* For a fixed column, multiplication by $f$ gives a bijection from monic quotients
  of the appropriate degree to the multiples in the band.
* Two primary polynomials with the same leading monomial and supporting prime agree.
  For a primary in $[s^2,2s^2)$ with a proper prime divisor, that prime is below $2s$.

These statements describe the entries. They do not assume any counting rules.
