# A common canonicality test

[Statement](statement.goal) · [Generator](../word_canonical.py) · [Audit](../audit_word_canonical.py)

For a short word, divide each requested bit position by the common field width. Agreement on the whole coefficient vector implies agreement on every short slot. For a packed long slice, equality of vectors gives the same packing table. In both cases a smaller positive representative would contradict the original minimality.

Run `bash cells/transfer/replay.sh word_canonical` for 145,295 inferences and 23 bounded inductions.
