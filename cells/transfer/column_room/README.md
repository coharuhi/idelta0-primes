# Space for field values

[Statement](statement.goal) · [Generator](../column_room.py) · [Audit](../audit_column_room.py)

Write $H=U^6$, $w=12h$, $v=4h$ and assume $h>0$ and $(8w)^4\le U$. The proof chooses $c=1+\lfloor 8H/v\rfloor$ and proves

$$8H\le cv<16H,\qquad v(h+5)\le H,\qquad v(U^2+1)\le H.$$

Thus a $16H$-bit word can hold one $v$-bit field value for each column, with a spare bit for a positive marker. Both kinds of coefficient vectors also fit.

Run `bash cells/transfer/replay.sh column_room` for 145,527 inferences and 22 bounded inductions.
