# Transporting a cell test

[Statement](statement.goal) · [Generator](../stable_cell.py) · [Statement audit](../audit_stable_cell.py)

Suppose two words retain the same holes below the current width. For any fixed block, a passing test in the second word gives a passing test at the same digit in the first. Indeed, both words give the same occupied colors at every evaluation point. An induction on the color prefix shows that the counts coincide. Thus the same holes have the same ranks, including the absence of earlier marks. At width one the pigeon marks are already independent of the word.

Run `bash cells/transfer/replay.sh stable_cell` for the statement audit and the raw proof with 425,945 inferences and 73 bounded inductions.
