# From matches of representatives to the collision conclusion

[Statement](statement.goal) · [Combined generator](../matched_merge.py) · [Merge proof](../matched_rows.py) · [Statement audit](../audit_matched_merge.py)

This extends the [counted merge](../counted_merge/README.md). Both numerical comparisons and the bound of $K$ on the number of hits in a child row are now derived in the combined proof.

## What the proof uses

For each stage and sample, one incidence table is shared by the two orders of the window. An entry $k<M$ can mark a hole $h$ in an auxiliary row. This partial map is assumed single-valued and injective. The two conditions connecting the table to cells are as follows.

* In the first order, for each field pair $u$, child $c$, digit $d$ and word with window index $(uq+c)q+d$, there is a cell at that stage and block whose canonical representatives match precisely the entries assigned to $c$.
* In the second order, for every row $s$, digit $d$ and word with window index $sq+d$, the entries hitting $s$ mark members of the corresponding parent cell, for every admissible scale and block.

The color and root hypotheses allow the parent to select members up to the cutoff. Ownership of entries, one reading per field pair, and the regular and exceptional coincidence conditions are still needed.

## How the tests follow

[Reading the low digit](../mask_digit/README.md) shows that the tested digit of the placed word is $d$ in either order. For an arbitrary index below $Pq^2$, two divisions give the first decomposition. A passing child therefore gives a [passing numerical test](../child_row/README.md). Placing a word with the other two coordinates zero proves the cap for every child. In the reverse direction, uniqueness of the low digit identifies the digit specified in the parent test. [Ranking the hits](../parent_row/README.md) then proves that the cell passes.

The original input rows remain the free relation on pigeons below $2n$. The conclusion is checked against the same WPHP matrix. The result remains conditional on constructing the tables with the stated properties, as well as on the field, sampling, reader and parameter requirements.

Run `bash cells/transfer/replay.sh matched_merge` for the statement audit and the raw proof with 8,294,921 inferences and 1,665 bounded inductions.
