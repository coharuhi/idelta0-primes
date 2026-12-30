# Constructing the long columns

[Statement](statement.goal) · [Generator](../column_merge.py) · [Construction](../edit_rows.py) · [Audit](../audit_column_merge.py)

The [reader proof](../output_merge/README.md) needed a designated vector in each column and had to assume that those vectors agreed with the chosen edit. Here the designated vector is the [least positive code](../edit_realize/README.md) for the corresponding column of the selected edit. Existence and preservation of the edited and earlier outputs are both derived in the combined proof.

The [capacity calculation](../edit_capacity/README.md) supplies eight further numerical facts. All 64 facts are proved for one choice of parameters. The audit substitutes the definitions inside the remaining formulas and counts 13 hypotheses before the [original matrix](../../../lk/certs/wphp.goal), including the connection to the polynomial data.

Run `bash cells/transfer/replay.sh column_merge`. The untrimmed shared proof has 10,365,511 inferences and 1,866 bounded inductions.
