# Constructing the short edits as well as the long columns

[Statement](statement.goal) · [Generator](../stage_merge.py) · [Construction](../stage_rows.py) · [Audit](../audit_stage_merge.py)

The [long column proof](../column_merge/README.md) already constructs the long candidates. This extension supplies one [least positive candidate](../edit_realize/README.md) at each short stage. Both orders of every test at that stage use this same candidate, as the [address proof](../edit_address/README.md) shows. The proof derives preservation of every earlier defined dyadic slot and agreement at the requested slot.

The short score premise no longer asks for edit compatibility. The short polynomial premise now specifies what must hold at the selected code. The proof itself finds the code. These were parts of two larger hypotheses, so the top-level count remains 13. Algebraic, scoring and interpretation hypotheses still precede the collision conclusion.

Run `bash cells/transfer/replay.sh stage_merge` for 10,413,005 shared inferences and 1,870 bounded inductions. The audit checks all 65 numerical facts and the exact matrix.
