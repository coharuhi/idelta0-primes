# Field-width columns in the collision proof

[Statement](statement.goal) · [Generator](../width_merge.py) · [Construction](../field_columns.py) · [Audit](../audit_width_merge.py)

This extends [stage_merge](../stage_merge/README.md). In a long reader, column $j$ supplies bit $i$ at word position $ci+j$. Each column now holds $v=4h$ bits, the width of one field value. Only positions below $8H$ are used. The [space calculation](../column_room/README.md) provides the column count and strict room for a marker. The proof derives the reader projection even when the final row of positions is incomplete.

Run `bash cells/transfer/replay.sh width_merge` for 10,423,286 shared inferences and 1,870 bounded inductions. The independent audit checks all 67 numerical facts and the collision matrix under 13 remaining hypotheses. Packing the evaluated columns and proving their algebraic and scoring laws remain separate tasks.
