# A bounded history of dependent choices

[Statement](statement.goal) · [Generator](../history.py) · [Audit](../audit_history.py)

Suppose a row has width \(v>0\), the number of stages is \(T\), and \(vT<d\) with \(U=2^d\). At stage \(i<T\) a total relation chooses a word below \(U\). The relation may inspect a proposed history, but agreement on the rows strictly before \(i\) must preserve admissibility.

There is one history below \(U\) whose row at every stage contains the low \(v\) bits of an admissible choice for that history. Bounded induction appends one row at a time by [rectangular packing](../field_blocks/README.md). Prefix agreement transfers both the earlier choices and the newly selected word to the extended history.

Run `bash cells/transfer/replay.sh history` for 155,810 inferences and 26 bounded inductions.
