# Total incidence in a monic band

Run `bash cells/transfer/replay.sh primary_bands` from the repository root.
The strict checker accepted 3,422,451 inferences, including 816 bounded inductions.
The [audit](../audit_primary_bands.py) verifies both layers of counters in the
[goal](statement.goal).

For $d=2^k\le m$, take the rows of the [primary-divisor matrix](../primary_rows/README.md)
indexed by $d,d+1,\ldots,2d-1$. The sum of the column counts is $dk$.

The [proof](../primary_bands.py) adds one row at a time. With no rows each column
is zero. Appending a row increases each column counter by the corresponding
indicator. Two pointwise inequalities show that the total increases by the
count of the new row, which is exactly $k$.
