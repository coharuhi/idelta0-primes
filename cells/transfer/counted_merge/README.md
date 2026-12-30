# Removing the two auxiliary arrays from the merge assumptions

[Statement](statement.goal) · [Generator](../counted_merge.py) · [Statement audit](../audit_counted_merge.py)

This extends the [ranked cell proof](../ranked_cells/README.md). The two XOR comparisons now use the [arithmetic digit tests](../count_tests/README.md) directly. Before the merge, the target of the comparison is a predicate on the child count. After it, the source is a predicate on the number of representatives of a given reading. Both counts come from the same incidence table. The two assumptions connecting auxiliary binary rows to the counts have been discharged.

There are still two comparisons with actual cells to prove. A passing child must supply enough representatives in the child row. A sufficiently large parent row must give enough distinct surviving holes in the parent. The incidence, field, sampling, reader and size conditions are also still present. The conclusion under these hypotheses is the original free-relation collision statement.

Run `bash cells/transfer/replay.sh counted_merge` for the statement audit and the raw proof with 7,259,682 inferences and 1,436 bounded inductions.
