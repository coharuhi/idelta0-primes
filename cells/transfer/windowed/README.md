# Tests on overlapping windows

The [combined proof](statement.goal) now derives the initial sample hits, both empty-mask comparisons and all the directed steps of the [joined proof](../joined/README.md), allowing a separate unchanged case. Write $q=K^2$, $P=p^2$, $N_m=Pq^2$ for the mask range and $L=p^4$ for the public test range. Use $w_m$ mask positions and pitch $D$, with $JD+w_m\le H$. Adjacent windows can overlap.

At stage $j$ the first $t$ bits of mask $a$ act at positions $jD,\ldots,jD+t-1$. The stage predicate is $F_j$ on the first side and $F_{j+1}$ on the second. Both sides use the same window. We give every prefix its own test number. For side $e=0,1$ put

$$
 k=(2j+e)(w_m+1)+t,\qquad f=N_m k+a .
$$

This wider menu fits since $2(J+1)(w_m+1)\le p$ and $N_m\le p^3$. The [two table identities](../audit_windowed.py) say that test $f$ evaluates the corresponding masked predicate, and that row $kP+u$ at column $a$ evaluates it on sample $u$.

The [prefix lemma](../windows/README.md) shows that the empty mask does nothing. From $F_0$ holding on all words, construct a word for each sample and prove the initial hits. At a zero bit the proof directly compares the sample counts. At a set bit the prefix lemma supplies the required change of test, in reverse order on the second side. The [common shift](../row_shift/README.md) and the two public readers then apply.

The remaining inputs include the local merge and its two changes of order, the final quotient conditions, the stage and sample table interpretations, the field data and the numerical bounds. This is still a conditional contradiction.

## Replay

Run `bash cells/transfer/replay.sh windowed`. The raw proof contains 6,364,167 strict steps and 1,264 bounded inductions.

| Checked edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,210,010 | 301 | 157,617,285,490 |
| [Set](padded-set.txt) | 641,988 | 301 | 47,774,048,784 |

Maximum quantifier depths are 221 overall and 217 in induction matrices. The largest matrix has 5,071,727 symbols. These proofs use sharing. The literal replay covers the separate mask-prefix lemma.
