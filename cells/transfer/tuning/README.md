# One choice satisfying all 51 numerical conditions

[Statement](statement.goal) · [Generator](../tuning.py) · [Audit](../audit_tuning.py)

For **every** $n$, the proof constructs parameters for which all 51 numerical hypotheses of the [scheduled merge](../scheduled_merge/README.md) hold simultaneously. The audit substitutes the choices into the actual list of hypotheses reconstructed by the earlier audit. The bound involving the tape alphabet holds for every $B<X$.

* The [ambient choice](../ambient/README.md) gives $H=2^{6e}$, $X=2^H$ and $U=2^e$. The formalized doubling argument takes $K=H$, $A=3H/4$, $q=H^2$, $p=H^4$ and $P=p^2$.
* For $h=6e$, the digit width is $2h$, the pitch is $10h$ and the window width is $w=12h$. The [stage count](../stage_count/README.md) gives a power $Q=q^J$ with $4n\le Q$, enough room for the padded input.
* The [sixth-root estimate](../sixth/README.md) supplies the [error budgets](../error_budget/README.md) with $T=U^2w^3$ seed bits. The [reader sizes](../reader_sizes/README.md) use the same $H,X,w,T$.

This numerical theorem is unconditional. The [combined collision proof](../tuned_merge/README.md) still requires the auxiliary table properties.

Run `bash cells/transfer/replay.sh tuning` for 449,247 raw inferences and 41 bounded inductions.
