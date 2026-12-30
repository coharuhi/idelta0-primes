# Products of bounded binary places

[Statement](statement.goal) · [Generator](../place_products.py) · [Statement audit](../audit_place_products.py)

If $u,v,w$ are the first positive numbers with logarithms $i,j,i+j$, respectively, then $w=uv$. The induction on $j$ bounds both varying witnesses and uses the predecessor law for first logarithmic places. For $j<J$, given $q=2^r$ and $Q=2^{Jr}$, the proof produces the widths $t=2^{jr}$ and $T=2^{(j+1)r}$ and the remaining factor $U=2^{(J-j-1)r}$, all at most $Q$. It checks $T=qt$ and $Q=TU$.

Run `bash cells/transfer/replay.sh place_products` for the statement audit and the raw proof with 143,830 inferences and 24 bounded inductions.
