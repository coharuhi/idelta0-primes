# From a row of hits to a passing parent

[Statement](statement.goal) · [Generator](../parent_row.py) · [Statement audit](../audit_parent_row.py)

Fix a padded parent cell of width $t>1$. The row under consideration has $M$ entries and $a$ hits. Suppose every hit marks some member of the parent cell, and a hole cannot be marked by two different entries. The index of a hole can be much larger than the entire row.

For any $l\le a,K$, choose a hole for each $i<l$ at a hit with exactly $i$ earlier hits. The [prefix induction](../colour_count.py) supplies such a hit. If two indices choose the same hole, disjointness makes their row entries equal and uniqueness of the prefix value makes the indices equal. The [occupied color argument](../occupied_cells/README.md) therefore fills $l$ positions in the parent, under its color and root hypotheses.

Take $l=a$ when $a\le K$ and $l=K$ otherwise. If the quadratic digit test accepts $a$, the same witness $r$ proves that the actual parent cell passes. No count of all its surviving holes is used.

Run `bash cells/transfer/replay.sh parent_row` for the statement audit and the raw proof with 1,373,763 inferences and 297 bounded inductions.
