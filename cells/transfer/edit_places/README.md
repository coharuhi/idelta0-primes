# From the slot test to a binary exponent

[Statement](statement.goal) · [Generator](../edit_places.py) · [Audit](../audit_edit_places.py)

The reader accepts a positive slot number if every divisor greater than one is even. For any accepted slot $x$ up to $2^m$, bounded induction gives $j<x$ with $x=2^j$. The proof divides a nonunit slot by two, passes the divisor test to the quotient, then doubles the resulting binary place. Monotonicity gives $j\le m$.

Run `bash cells/transfer/replay.sh edit_places` for 151,060 raw inferences and 28 bounded inductions.
