# Two orders for the positions in a window

A mask acts on $w=D+r$ consecutive positions, with $r\le D$. In increasing order the window holds the current digit, the field pair and the next digit. Adjacent windows have pitch $D$, so the next digit becomes the current digit.

The [statement](statement.goal) describes the map from a physical position $t$ to a numerical bit position $b$.

| Physical interval | Before the merge | After the merge |
| --- | --- | --- |
| $[0,r)$ | $[0,r)$ | $[r,2r)$ |
| $[r,D)$ | $[2r,w)$ | $[2r,w)$ |
| $[D,w)$ | $[r,2r)$ | $[0,r)$ |

Each interval maps by translation. If the two left endpoints are $i,k$, the equation is $t+k=b+i$. For each of the two orders the proof establishes totality and uniqueness in both directions. Empty blocks are allowed.

Run `bash cells/transfer/layout/literal.sh` for the [fully expanded strict proof](strict.txt). It has 16,973 inferences and no induction. The [tree](tree.txt) has one use of each nonfinal step. Run `bash cells/transfer/replay.sh layout` for the original 20,201 steps and the [statement audit](../audit_layout.py). Trimming gives 9,997 [strict](padded-strict.txt) or 7,809 [set](padded-set.txt) steps.

See [placing a full mask](../placement/README.md) for the application.
