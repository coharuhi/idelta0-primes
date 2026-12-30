# Constructing the incidence table in the combined proof

[Statement](statement.goal) · [Generator](../numbered_merge.py) · [Construction](../numbered_rows.py) · [Statement audit](../audit_numbered_merge.py)

The [previous collision proof](../matched_merge/README.md) needed a matching of representatives to table entries and a description of the cells for each ordered word. This proof constructs those objects.

1. For the unmodified sampled word $x$, [locate a parent](../located/README.md) with index $b$ and its children of width $t$. All placements in the first order select the specified child $bq+c$. Every placement in the second order leaves the parent fixed.
2. [Number the occupied positions](../enumeration/README.md) in the children of $x$. This gives the length $M$ of the row and a bounded formula relating each $k<M$ to a unique child, position and hole.
3. [Define the incidence predicate](../register/README.md) by that formula. Disjointness follows from disjointness of the input rows. The proof derives ownership, the matching with each child's canonical positions, and inheritance of unique readings.
4. [Transport a passing test](../stable_cell/README.md) from a placed word to the fixed child of $x$ using agreement of earlier survivors. In the parent, each hit comes from a distinct hole reached by the parent block. Preservation of that hole by the new reading supplies the other half of the membership proof.

## What remains assumed

For each stage and sample the merge still needs a generated word and a table giving one reading for each hole and field pair. Earlier survivors must agree in the first order. In the second order, earlier survivors with the chosen reading must survive in the parent. There is still a condition on regular and exceptional coincidences for two numbered entries. The other color, field, sampling, reader and parameter requirements also remain. None of these is a new axiom of the checker. They occur in the checked conditional statement.

The statement audit reconstructs the definition of every incidence from the two inner counter graphs, checks the counter laws, and matches the final matrix against the original free-relation WPHP goal.

Run `bash cells/transfer/replay.sh numbered_merge` for the statement audit and the raw proof with 8,736,842 inferences and 1,726 bounded inductions.
