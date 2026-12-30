# Constructing the short and long comparison rows

[Statement](statement.goal) · [Generator](../comparison_merge.py) · [Row proofs](../comparison_rows.py) · [Audit](../audit_comparison_merge.py)

The [sample rows](../sampled_merge/README.md) compute the outcome for a specified slot and seed. The counters also use four comparisons for a short pair and two for a long pair. This proof supplies all six from the tests themselves.

* Below $pP$ the first coordinate gives the slot and the seed.
* The short addresses start at $X^5$. Dividing the offset by four identifies the choice of shift and whether the last bit changes. Successive divisions recover the test, both shifts and the stage.
* The long addresses start at or above $X^6$. Division by $P$ recovers the seed. The remaining column number determines the orientation, test and three coefficients of the row.

The proof constructs all 51 earlier sizes and both extra bounds separating the ranges. Every claimed row value is an equivalence. In particular a witness from a different branch cannot change the answer to a query.

Run `bash cells/transfer/replay.sh comparison_merge` for 10,242,410 raw shared inferences and 1,854 bounded inductions. The exact free-relation collision matrix still depends on algebraic data and the construction of the predictions and readers. There are no assumptions specifying the contents of the operational sample or comparison rows.
