# Coincidences are roots of the difference

[Statement](statement.goal) · [Generator](../horner_difference.py) · [Audit](../audit_horner_difference.py)

Over the binary field, addition and subtraction agree. Given two vectors, the proof stores the bitwise XOR of their coefficients in a single code. At every field point where the vectors have equal evaluations, this code vanishes. The proof compares three [Horner traces](../horner_scan/README.md) by bounded induction and uses the field addition rule on each block.

For use with the [division argument](../horner_division/README.md), it remains to show nonvanishing of the coefficient vector and the relevant degree bound for each application.

Run `bash cells/transfer/replay.sh horner_difference` for 215,532 inferences and 47 bounded inductions.
