# A word determines its earlier survivors

[Statement](statement.goal) · [Generator](../schedule.py) · [Statement audit](../audit_schedule.py)

The pitch is $D$ and the field has size $p$. A word supplies $D$ bits starting at position $iD$ for each stage $i$. They encode one of $p^2 q$ readings. At width $L=q^j$, a hole survives if its [computed reading](../shear/README.md) at every earlier width $q^i<L$ equals the corresponding part of the word. The formula quantifies only over supplied, bounded places.

Two such holes in an interval $[cL,(c+1)L)$ must be equal. Within a parent interval of width $qt$ the high quotient $c$ is fixed. The same reading gives the same evaluation point, multiplier and output digit. The least color for that point and quotient is unique. Cancelling the common XOR therefore recovers the same input digit. Both holes lie in the same interval of width $t$. Bounded induction starts with singleton intervals and uses this implication at each step. No totality, root bound or field cancellation law is used here.

Run `bash cells/transfer/replay.sh schedule` for the audit and 435,921 raw inferences with 63 bounded inductions.
