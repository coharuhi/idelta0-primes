# The competition argument in the collision proof

[Statement](statement.goal) · [Generator](../competitor_merge.py) · [Construction](../competitor_rows.py) · [Audit](../audit_competitor_merge.py)

This extends [palette_merge](../palette_merge/README.md). The trial for a candidate uses the actual low bit of a field product and its Horner evaluation. A reference score has a separate counter. This lets the proof define the reader before choosing a missed edit. A second construction then uses the reader to define the reference and the competitors.

The [competitor theorem](../competitors/README.md) supplies both isolation conditions in each of the two short orders and at every long slice. The fresh-label count now counts actual multiplier labels.

Run `bash cells/transfer/replay.sh competitor_merge` for 11,611,060 inferences and 2,244 bounded inductions. The independent audit checks all 74 size facts and the free-relation collision conclusion under six hypotheses.
