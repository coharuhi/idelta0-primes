# The actual signed queries in the collision proof

[Statement](statement.goal) · [Generator](../query_merge.py) · [Derivation](../query_rows.py) · [Audit](../audit_query_merge.py)

This extends [word_merge](../word_merge/README.md). Each candidate score counts agreement between a polynomial prediction and the signed test at the decoded address. The reference score counts agreement between that same test and the bit supplied by the corresponding assignment. The [address lemma](../query_cell/README.md) identifies every test. Division at the two score positions gives the same polynomial prediction.

The two public score implications follow by inserting the address. For the other two comparisons the proof extracts the reference code from the address and uses the appropriate bit equation. There is no independent correctness table.

Four hypotheses precede the free-relation collision matrix.

1. The field laws for the operation graphs.
2. The digit law for field addition.
3. At stage \(i\), the short assignment agrees on each sample with the polynomial prediction for the chosen short edit.
4. On slice \(y\), the long assignment agrees on each sample with the polynomial prediction for the packed slice code.

The last two hypotheses still require a construction of compatible assignments. In particular a short query at a stage may use all earlier short assignments.

Run `bash cells/transfer/replay.sh query_merge` for 11,896,818 inferences and 2,298 bounded inductions. The independent audit reconstructs the signed queries and the two bit equations, checks the 75 size facts and verifies the collision conclusion.
