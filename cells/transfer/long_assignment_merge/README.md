# Constructing the long assignment

[Statement](statement.goal) · [Generator](../long_assignment_merge.py) · [Derivation](../long_assignment.py) · [Audit](../audit_long_assignment_merge.py)

The long test makes no call to either bit assignment. A second reader uses the genuine long tests and makes both short branches constantly false. Its slice code therefore depends on neither assignment. Define the long bit by decoding a slice and a position and using the polynomial prediction for this auxiliary slice code.

The [logical transfer](../formula_transfer.py) derives the auxiliary slice condition from the actual one. The only differing subformulas are short branches at long addresses. Each is impossible by the address inequalities, independently of the unbounded variables of the counter. Uniqueness of the slice and of the least positive packing code then gives the long bit equation in [query_merge](../query_merge/README.md).

Three hypotheses remain, the field laws, the addition digit law and the short bit equation. Run `bash cells/transfer/replay.sh long_assignment_merge` for 12,203,084 inferences and 2,345 bounded inductions.
