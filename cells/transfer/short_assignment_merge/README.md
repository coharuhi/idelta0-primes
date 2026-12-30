# The collision proof under just the field conditions

[Statement](statement.goal) · [Generator](../short_assignment_merge.py) · [Derivation](../short_assignment.py) · [Audit](../audit_short_assignment_merge.py)

The [long assignment](../long_assignment_merge/README.md) is already independent of the short choices. For the short assignment use a [bounded history](../history/README.md) of the slots in the selected edits. The proof checks that all rows together fit in one word. A [signal lemma](../history_signal/README.md) recovers the prediction from those slots and the least positive representative.

The essential dependence check concerns a proposed edit at stage \(i\). Any key inside the reader has index below twice the code bound, so its address belongs to the stage \(i\) interval. A successful short query therefore decodes stage \(i\) and only tests history bits guarded by a strict inequality with \(i\). The long branches are independent of the history. The proof transports this agreement through the reader formula, including the bounded search for the first missed edit. Bounded induction now gives the history and its local bit equations.

The history is an internal witness. The proof uses the counter laws locally and exports the size witnesses, 76 numerical facts, and a collision implication with exactly two field hypotheses.

1. The two operation graphs form a field of characteristic two.
2. Addition acts by exclusive or on each binary digit.

The audit checks the exact field formulas and compares the collision matrix against [the original WPHP goal](../../../lk/certs/wphp.goal). The new proof remains conditional.

Run `bash cells/transfer/replay.sh short_assignment_merge` for 11,973,716 inferences and 2,349 bounded inductions.
