# Canonical coefficient vectors

[Statement](statement.goal) · [Generator](../canonical_edit.py) · [Audit](../audit_canonical_edit.py)

Both readers choose a least positive edit. This also makes their codes the least positive representatives of their coefficient bits. A smaller representative would give the same projection at every dyadic slot, hence satisfy the same edit conditions. The argument locates each slot by its exponent and uses the bit equality only within the block width.

This lets the long reader restrict its search to canonical codes without knowing which edit was chosen. Distinct canonical codes must have distinct coefficient vectors.

Run `bash cells/transfer/replay.sh canonical_edit` for 161,556 inferences and 28 bounded inductions.
