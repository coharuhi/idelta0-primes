# Higher bits after appending a digit

[Statement](statement.goal) · [Generator](../place_shift.py) · [Statement audit](../audit_place_shift.py)

For $d<q=2^r$ and $r+i<n$, the bit of $gq+d$ at $r+i$ is the bit of $g$ at $i$. Use the [place product](../place_products/README.md) to identify the two binary places and multiply the quotient bounds by $q$. The bound on $d$ preserves the strict upper inequality.

Run `bash cells/transfer/replay.sh place_shift` for the statement audit and the raw proof with 146,368 inferences and 24 bounded inductions.
