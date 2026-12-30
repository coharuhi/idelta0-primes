# Which edit does a short address use?

[Statement](statement.goal) · [Proof](../edit_address.py) · [Audit](../audit_edit_address.py)

Each stage has two addresses per key. A stage occupies the interval from its first address to the next stage's first address, excluding the right endpoint. Both orders are inside this interval. Positive spacing makes the stage unique, and the long addresses start at or beyond the final endpoint.

Run `bash cells/transfer/replay.sh edit_address` for 3,686 raw shared inferences.
