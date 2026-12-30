# Recovering a signal from a history row

[Statement](statement.goal) · [Generator](../history_signal.py) · [Audit](../audit_history_signal.py)

The [history](../history/README.md) saves the low bits of a word in one flat row. The edit uses the same bits in a rectangular array. A least positive representative in the rectangular format is unique when its flat bits are fixed. Thus reading the signal of any matching least representative gives exactly the desired signal. Changing the rest of the history preserves it.

Run `bash cells/transfer/replay.sh history_signal` for 136,262 inferences and 22 bounded inductions.
