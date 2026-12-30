# The quotient field in the moving-digit convention

[Statement](statement.goal) · [Generator](../binary_field.py) · [Audit](../audit_binary_field.py)

A polynomial coefficient at a dyadic mask is the high half of a quotient interval. The moving-digit reader uses the odd quotient at a position specified by its logarithm. The proof identifies the two intervals and checks that every requested position has the required mask. Together with [polynomial reduction](../residue_field/README.md) this gives both field conditions for an irreducible code in \([p,2p)\).

Run `bash cells/transfer/replay.sh binary_field` for 2,515,553 inferences and 585 bounded inductions.
