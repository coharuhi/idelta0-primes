# Representatives of a padded cell

[Statement](statement.goal) · [Generator](../cell_slots.py) · [Statement audit](../audit_cell_slots.py) · [Cell definition](../cell_edges/README.md)

Fix a word $y$, block number $b$ and **positive** scale $t$. The cell consists of holes below $AQ$ reached from a padded pigeon in $[Ktb,Kt(b+1))$ that also survive every prescribed split below width $t$. The cutoff $K$ bounds the number of positions for which we seek distinct representatives.

For this cell, let $a$ be the maximum $l\le K$ for which the first $l$ positions of one table are filled according to the actual cell test. The [bounded choice proof](../slots/README.md) yields a formula picking one member of the cell at each $i<a$. The picks at two different positions cannot coincide. At $t=1$ the first mark comes from a padded pigeon. At $t>1$ it comes from the chosen table. The digit test is proved equivalent to the quadratic threshold with this $a$.

The maximum here is over the available marks. For arbitrary marks it may undercount the cell. The converse inequality in the paper needs a construction of marks that can represent every sufficiently short bounded selection.

Run `bash cells/transfer/replay.sh cell_slots` to check the statement and all 5,200 strict inferences, including four bounded inductions.
