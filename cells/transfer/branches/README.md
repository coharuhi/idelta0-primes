# Distinct representatives across children

[Statement](statement.goal) · [Generator](../branches.py) · [Statement audit](../audit_branches.py)

Fix a word $x$, a positive child width $t$, and a parent index $b$. Child $c<q$ has block index $bq+c$. Position $i<K$ is occupied if $i$ is below the maximum attainable length in this child. Its hole is the canonical representative at position $i$ for that maximum.

Under $K>0$, $n>0$ and disjointness of the original pigeon rows below $2n$, every occupied pair $(c,i)$ determines a unique hole and no two pairs determine the same hole. A shared hole would force the same padded pigeon, hence the same child by division by $Kt$, then the same position by the cell theorem. A pigeon at local offset $v<Kt$ in child $c$ is at offset $Ktc+v$ in the parent. Thus the parent block reaches the hole. Survival under a new reading is a separate condition.

Run `bash cells/transfer/replay.sh branches` for the statement audit and the raw proof with 450,360 inferences and 74 bounded inductions.
