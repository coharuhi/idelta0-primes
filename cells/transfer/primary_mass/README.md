# The top band contains at least m primary labels

Run `bash cells/transfer/replay.sh primary_mass` from the repository root.
The strict checker accepted 4,023,669 inferences, including 954 bounded inductions.
The [audit](../audit_primary_mass.py) checks the [counter and lower bound](statement.goal).

Write $m=2^v=2d$. Compare the [column counts](../primary_columns/README.md)
for the monic bands beginning at $m$ and $d$. A valid label for $f<m$
contributes twice its earlier count. A valid label for $m\le f<2m$
contributes one in the higher band. Invalid positions contribute nothing.

If $L$ is the number of valid labels for the higher band, the [proof](../primary_mass.py)
sums the pointwise inequality and uses the [two band totals](../primary_bands/README.md)
to obtain $mv\le 2d(v-1)+L$. Cancellation gives $m\le L$.
