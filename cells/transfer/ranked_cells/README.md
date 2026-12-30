# Using occupied colors in the collision proof

[Statement](statement.goal) · [Generator](../ranked_cells.py) · [Statement audit](../audit_ranked_cells.py)

The [conditional collision proof](../collision/README.md) now uses the [occupied color ranks](../occupied_cells/README.md) in every stage. A point is chosen below $H^4$. At widths greater than one, the mark for position $i$ means that the color of the hole has exactly $i$ occupied predecessors. At width one the corresponding padded pigeon still supplies the mark.

The combined proof constructs the prefix counts of occupied colors. The first and last cells need no assumptions about separation of colors. The intermediate merge still assumes both numerical comparisons and the incidence conditions. The color table and dyadic choices still require bounded definitions with the intended properties. The remaining parameter, field and sampling conditions of the earlier proof also apply. This is a conditional derivation of the collision matrix for the original free relation.

Run `bash cells/transfer/replay.sh ranked_cells` for the statement audit and the raw LK proof with 6,885,673 inferences and 1,353 bounded inductions.
