# The polynomial palette in the collision proof

[Statement](statement.goal) · [Generator](../palette_merge.py) · [Construction](../palette_rows.py) · [Audit](../audit_palette_merge.py)

This extends [interpolation_merge](../interpolation_merge/README.md). The [colour of a hole](../hole_palette/README.md) is the same evaluation in the schedule of previous readings, the count of occupied colours, and the proof of the frequency bound. The numerical argument shows $AQ\le HQ\le X$, that every hole fits the coefficient rectangle, and that the number of columns is at most the degree allowance.

Run `bash cells/transfer/replay.sh palette_merge` for 11,100,486 inferences and 2,050 bounded inductions. The independent audit checks all 74 size facts and the free-relation collision conclusion under seven hypotheses. These concern the field, its addition law and the two prediction arguments.
