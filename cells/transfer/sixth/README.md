# The window width fits the sixth root

[Statement](statement.goal) · [Generator](../sixth.py) · [Audit](../audit_sixth.py)

Suppose $e\ge64$ and $H=2^{6e}$. Put $w=72e$. The proof constructs $U=2^e$ with $U^6=H$, $(8w)^4\le U$ and $64w\le H$. The induction proves $2^{40}i^4\le2^i$ for available places with $i\ge64$. The base is equality. For the step, $(i+1)^4-i^4\le15i^3\le i^4$.

Run `bash cells/transfer/replay.sh sixth` for 203,350 inferences and 28 bounded inductions.
