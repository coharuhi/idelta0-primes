# Representatives in the padded cells

[Statement](statement.goal) · [Generator](../occupied_cells.py) · [Statement audit](../audit_occupied_cells.py)

Fix a word $y$, block $b$ and positive width $t$. A hole belongs to this cell if it survives the choices specified by $y$ below width $t$ and a padded pigeon in block $b$ reaches it. Apply the [occupied color count](../representatives/README.md) to this membership predicate. The prefix laws are conclusions. At width one the slot still belongs to the corresponding pigeon. At greater widths slot $i$ looks for a hole whose color has exactly $i$ occupied predecessors at the chosen point.

The proof obtains a maximum length up to $K$, relates it to the digit test, and gives canonical distinct representatives. At width greater than one it also proves that any $l\le K$ distinct members selected by bounded rows can fill $l$ slots. This direction uses $K,d\le H$, the root conditions and the stated color hypotheses. No list of representatives is assumed.

Run `bash cells/transfer/replay.sh occupied_cells` for the statement audit and the raw LK proof with 1,205,318 inferences and 258 bounded inductions.
