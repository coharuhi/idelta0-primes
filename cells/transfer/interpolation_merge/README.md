# Interpolation in the full collision argument

[Statement](statement.goal) · [Generator](../interpolation_merge.py) · [Construction](../interpolation_rows.py) · [Audit](../audit_interpolation_merge.py)

This extends [algebra_merge](../algebra_merge/README.md). Every long column test now reads a bit of an actual Horner evaluation of the canonical column, padded with zero coefficients after the last edit slot. The proof supplies the [root cover for common fits](../column_polynomial/README.md) to the rank argument. It proves that the last slot is within the rank bound and that all slots fit in the common vector.

Run `bash cells/transfer/replay.sh interpolation_merge` for 10,847,988 inferences and 1,992 bounded inductions. The independent audit checks all 71 size facts and the free-relation collision conclusion under nine hypotheses.
