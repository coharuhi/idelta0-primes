# A moving window preserves earlier readings

[Statement](statement.goal) · [Generator](../changes.py) · [Statement audit](../audit_changes.py)

At stage $j$ the window begins at bit $jD$. For $i<j$, every position in $[iD,(i+1)D)$ lies strictly to its left. Replacing the window in the first order therefore preserves the [survival test](../schedule/README.md) at width $t=q^j$ in both directions.

For the second order, write the numerical index as $s q+d$ with $d<q$. The physical positions $v<D$ correspond to numerical positions $r+v$, where $q=2^r$. The proof checks both bands of this layout. Dividing by $q$ then shows that those $D$ positions encode $s$. A hole that previously survived and has reading $s$ survives at width $qt$. The proof obtains $2^D=p^2q$ from the window and digit sizes.

Run `bash cells/transfer/replay.sh changes` for the audit and 449,002 raw inferences with 65 bounded inductions.
