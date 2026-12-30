# Digit tests from incidence counts

[Statement](statement.goal) · [Generator](../count_tests.py) · [Statement audit](../audit_count_tests.py)

Write $q=K^2$, $P=H^8$, and $S=Pq$. For $b<P$, $t<q$ and $d<q$, the bit at $(bq+t)q+d$ in the first array tests the count of representatives assigned to child $t$. For $s<S$, the bit at $sq+d$ in the second array tests the number of hits in row $s$. In both arrays a count $a$ passes at digit $d$ if some $r<K$ has $r^2\le d$ and $K\le a+r$.

The formulas quantify over the coordinates and a bounded prefix value. Two applications of uniqueness of quotient and remainder recover $t,d$ from the first index. Uniqueness of prefix values identifies the count. In the other direction the coordinates and count themselves witness membership in the second array. LK constructs both prefix sums and proves $KX\le KY+2Sq$ for the numbers of true bits $X,Y$, assuming the four incidence hypotheses of [packing](../packing/README.md).

Run `bash cells/transfer/replay.sh count_tests` for the statement audit and the raw proof with 2,430,584 inferences and 513 bounded inductions.
