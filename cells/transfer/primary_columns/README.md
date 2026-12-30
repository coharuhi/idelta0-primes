# The exact count in a primary column

Run `bash cells/transfer/replay.sh primary_columns` from the repository root.
The strict checker accepted 3,411,447 inferences, including 808 bounded inductions.
The [audit](../audit_primary_columns.py) checks the [counter and conclusion](statement.goal).

Fix a column with a valid label for the primary polynomial $f$.
Let $e$ be its leading monomial. If $ec=d$ and $c,d$ are binary places,
the column has exactly $c$ marks in the band $[d,2d)$.

The [proof](../primary_columns.py) uses the [two polynomial maps](../primary_facts/README.md)
and [occupied labels](../labels.py). Every mark has a quotient in $[c,2c)$.
Distinct marks cannot share this label, by uniqueness of the product.
In the reverse direction each quotient produces a mark, and cancellation
shows that its product is a fresh label. Counting the occupied labels
in the two directions gives both inequalities.
