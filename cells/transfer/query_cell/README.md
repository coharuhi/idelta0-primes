# Reading a signed prediction query

[Statement](statement.goal) · [Generator](../query_cell.py) · [Audit](../audit_query_cell.py)

The address and score position determine a unique query. The two short orders use the two parities of the short key. Long keys occupy the later region. The score position selects one of two predictions on a single sample. The theorem covers all six combinations.

Run `bash cells/transfer/replay.sh query_cell` for 23,048 inferences and one bounded induction.
