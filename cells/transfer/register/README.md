# An incidence formula for the numbered representatives

[Statement](statement.goal) · [Generator](../register.py) · [Statement audit](../audit_register.py)

The [enumeration](../enumeration/README.md) associates each $k<M$ with one child $c$, position $i$ and hole $h$. Define an incidence at row $s$ if a triple for $k$ exists and either $s=S+c$, or $s<S$ and the hole has reading $s$ in the table of field outcomes. Here $S=Pq$ and $s=uq+d$ denotes digit $d$ for field pair $u$.

LK proves that the projection onto holes is single-valued and injective, every entry is owned by exactly one child, and every child row matches exactly the canonical representatives at that child. It also proves that if holes have one reading at each field pair, so do entries. The table of hole readings still needs a construction.

Run `bash cells/transfer/replay.sh register` for the statement audit and the raw proof with 753,194 inferences and 119 bounded inductions.
