# One parent for the whole window

[Statement](statement.goal) · [Generator](../located.py) · [Statement audit](../audit_located.py)

For each stage $j<J$ and original word, choose widths $t,T\le Q$ and a parent block $b<Q$ before considering either order of the window. The [bounded place products](../place_products/README.md) give $T=qt$ and a cofactor of $T$ in $Q$. The [block index](../index_word/README.md) gives $b$. Every $c<q$ gives a valid child $bq+c$, and the [two mask orders](../window_blocks/README.md) imply that the first order specifies this child and every admissible parent in the second order has width $T$ and index $b$. The universal statements about arbitrary words in this lemma are outside induction.

Run `bash cells/transfer/replay.sh located` for the statement audit and the raw proof with 244,180 inferences and 39 bounded inductions.
