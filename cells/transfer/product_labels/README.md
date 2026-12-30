# Fresh labels for regular coincidences

[Statement](statement.goal) · [Generator](../product_labels.py) · [Statement audit](../audit_product_labels.py)

For two different numbered entries, take their two [representatives](../enumeration/README.md). They are distinct surviving holes. Outside the exceptional roots from the [pair lemma](../fibers/README.md), a coincidence at point $x$ and multiplier $u$ gives a high-bit label $v<B$. Use $Bx+v$ as a label for the whole row. It is below $Bp$.

If the same label occurred earlier, division by $B$ would give the same point and the same high bits. The two entries determine the same two holes at either occurrence. The pair lemma then gives the same multiplier, and uniqueness of the reading gives the same digit. This contradicts strict precedence.

Run `bash cells/transfer/replay.sh product_labels` for the statement audit and the raw proof with 1,159,605 inferences and 200 bounded inductions.
