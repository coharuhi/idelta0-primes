# Root covers for the prediction argument

[Statement](statement.goal) · [Generator](../competitors.py) · [Audit](../audit_competitors.py)

Use the least requested code as the reference. Only the least positive representatives of coefficient vectors can compete. A competitor is active where its evaluation agrees with that of a distinct canonical reference. For each competitor a single nonzero polynomial covers all these points. For each distinct pair of active competitors a second difference polynomial supplies the exceptional points in the [two-copy agreement bound](../score_labels/README.md). The same evaluation rule supplies the reference value and identifies all distinct candidates sharing it.

The theorem is uniform in the request and in the test at each position. It assumes the field, its bitwise addition rule and the stated size bounds.

Run `bash cells/transfer/replay.sh competitors` for 472,150 inferences and 186 bounded inductions.
