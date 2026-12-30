# Constructing the sample rows

[Statement](statement.goal) · [Generator](../sampled_merge.py) · [Audit](../audit_sampled_merge.py)

The [public test](../public_merge/README.md) already evaluates a masked cell at a given word. A sample query additionally specifies a slot and seed by the address `slot · P + seed`. The [proof](../sampled_rows.py) shows that the slot is in range on both sides of each stage, decodes this address uniquely, and computes the required result. Both sample-row hypotheses disappear. The same definition is used in the counters that consume these answers.

The remaining comparison rows, field and reader assumptions still limit this to a conditional result. Run `bash cells/transfer/replay.sh sampled_merge` for 9,965,598 raw inferences and 1,854 bounded inductions.
