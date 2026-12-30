# The collision proof from one irreducible

Run `bash cells/transfer/replay.sh irreducible_merge` from the repository root.
The strict checker accepted 14,549,101 inferences, including 2,912 bounded inductions.

The [generator](../irreducible_merge.py) extends the [two-condition proof](../short_assignment_merge/README.md).
For the constructed size $p=H^4$, the remaining assumption says that some
$f$ in $[p,2p)$ represents an irreducible polynomial over the binary field.
The [arithmetic operations](../residue_rows.py) take the place of the auxiliary
field tables. The [quotient field](../residue_field/README.md) proves the field
laws, and the [bit interpretation](../binary_field/README.md) identifies addition
with the required digit rule.

The [audit](../audit_irreducible_merge.py) checks the polynomial condition and
the free-relation collision conclusion in the [exact goal](statement.goal).
The proof still needs the existence argument for the irreducible.
