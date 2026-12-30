# From a passing child to its row count

[Statement](statement.goal) · [Generator](../child_row.py) · [Statement audit](../audit_child_row.py)

A child has canonical representatives at positions below its maximum attainable length $a\le K$. Suppose the hits in a row correspond to exactly those representatives. More precisely, every position matches a hit and every hit matches a position, through a partial map from entries to holes that is single-valued and injective.

Count the hits matched to the first $i$ positions. At each step a fresh hit is available. If it had been used before, the two positions would have selected the same hole. Thus the row count is at least $a$. In reverse, each hit adds a fresh position below $a$, since a position selects a unique hole and different hits cannot mark that hole. This gives the other inequality.

The conclusion includes the bound by $K$ and the implication from passing the cell test to passing the numerical test. No color separation or root hypothesis is needed in this direction. The correspondence itself is a hypothesis.

Run `bash cells/transfer/replay.sh child_row` for the statement audit and the raw proof with 991,440 inferences and 203 bounded inductions.
