# Errors and isolation at the same scale

[Statement](statement.goal) · [Generator](../error_budget.py) · [Audit](../audit_error_budget.py)

Write $H=U^6$, $p=H^4$ and $P=p^2$. The seed length is $T=U^2w^3$. Take the isolation error $b=2H^6U^3$ and the stage allowance $E=4Tb+2b$. The proof checks both $2pPH<b^2$ and $2wHE\le P$, using the [fourth-power bound](../sixth/README.md). It also bounds the selector length and shows that $1+2w+T<H$ for the short reader.

Run `bash cells/transfer/replay.sh error_budget` for 251,497 inferences and 22 bounded inductions.
