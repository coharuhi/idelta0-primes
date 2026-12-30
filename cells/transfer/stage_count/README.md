# Choosing the number of stages

[Statement](statement.goal) · [Generator](../stage_count.py) · [Audit](../audit_stage_count.py)

Let $m$ be the floor logarithm of $n+1$. The digit width $r$, pitch $5r$ and window width $w=6r$ satisfy $64\le r$. Suppose that $64(m+3)\le H$, $64w\le H$ and $2^H=X$. Divide $m+3$ by $r$ and take $J$ to be one plus the quotient. The proof constructs $Q=2^{Jr}\le X$ with $1<Q$ and $4n\le Q$. It checks the stage budget, the last window's right endpoint and the number of mask prefixes.

Run `bash cells/transfer/replay.sh stage_count` for 169,386 inferences and 28 bounded inductions.
