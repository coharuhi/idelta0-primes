# Room for the requested reader outputs

[Statement](statement.goal) · [Generator](../edit_capacity.py) · [Audit](../audit_edit_capacity.py)

The [output projections](../output_merge/README.md) specify which bits a reader will see. This proof specializes [dyadic coding](../edit_code/README.md) to their actual lengths. It uses the size relations from the [common parameter choice](../tuning/README.md).

* For a long column, eight bits at each dyadic slot through $16H$ fit in one positive code below $X^{16}$.
* For the short reader, a complete word of $1+2w+T$ bits at each dyadic slot through $H$ fits in one such code.

Both results hold for an arbitrary binary relation giving the requested bits. The long assertion is for one column at a time. This lemma is separate from the combined proof. It remains to specialize the bit relation to the selected edit, prove agreement with the earlier defined slots, and connect these codes to the polynomial and prediction conditions.

Run `bash cells/transfer/replay.sh edit_capacity` for 296,667 raw inferences and 31 bounded inductions.
