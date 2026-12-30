# A single code for each evaluated slice

[Statement](statement.goal) · [Generator](../packed_merge.py) · [Construction](../packed_rows.py) · [Audit](../audit_packed_merge.py)

This extends [width_merge](../width_merge/README.md). For a point $y$, the bit in column $j$ and position $i$ is the $i$-th evaluation bit at $y$ of the chosen edit for column $j$. The proof [packs the rectangle](../field_blocks/README.md), takes the least positive code and proves it works at every long address for $y$.

The reader sees a proposed column code $a$, point $y$ and trial word $u$. It checks that $a$ is [canonical](../canonical_edit/README.md) and compares the evaluation bits of $a$ with block $j$ of $u$. This test has no reference to the intended edit. The proof derives the old matching premise using uniqueness of the chosen column. It also supplies the positive long target formerly included in the polynomial hypothesis.

**Still conditional.** Evaluation bits come from a relation. The proof still needs the field, polynomial and prediction laws, including the root bound for distinct column codes and the connection between the public tests and scores. The audit reconstructs the changed tests, all 67 numerical facts and the exact free-relation conclusion under 12 hypotheses.

Run `bash cells/transfer/replay.sh packed_merge` for 10,447,084 shared inferences and 1,874 bounded inductions.
