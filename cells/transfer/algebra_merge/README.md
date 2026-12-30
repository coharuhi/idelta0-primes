# Horner division in the full collision argument

[Statement](statement.goal) · [Generator](../algebra_merge.py) · [Construction](../algebra_rows.py) · [Audit](../audit_algebra_merge.py)

This extends [packed_merge](../packed_merge/README.md). All products in the survivor schedule and in the cell frequency calculation use the same multiplication graph. The proof derives the [projected product laws](../field_laws/README.md). At every application of the root count, the degree test now inspects a nonzero vector and its zero tail, and the zero test is a [Horner scan](../horner_scan/README.md). The proof supplies both root-count premises by [synthetic division](../horner_division/README.md).

The new assumptions explicitly specify a characteristic-two field and bitwise XOR addition. They replace the two projected product and two division hypotheses. Constructing this field is still required. Evaluation of the palette and the edited columns, the scoring rules and their links to the sampled tests are additional outstanding obligations.

Run `bash cells/transfer/replay.sh algebra_merge` for 10,720,262 shared inferences and 1,931 bounded inductions. The independent audit reconstructs all 69 size facts and the free-relation collision conclusion under 10 hypotheses.
