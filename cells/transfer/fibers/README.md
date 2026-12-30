# Regular and exceptional coincidences of two survivors

[Statement](statement.goal) · [Generator](../fibers.py) · [Statement audit](../audit_fibers.py)

Fix two distinct holes surviving below the dyadic width $t$. If they have equal high quotients $z$, equal [readings](../shear/README.md) force equal digits by the permutation law. The quotients by $t$ would then agree, contradicting [survivor uniqueness](../survivors/README.md). In this case any available polynomial works, since the readings never agree. The proof gets such a polynomial from the separation premise for the two holes.

If the high quotients differ, apply separation to those quotients. Outside the roots of the resulting code the two evaluations differ. For each multiplier giving the same reading to both holes, the [high bits of the product difference](../products/README.md) give a label below $B$ which no other agreeing multiplier at the same field point can use. The proof assumes polynomial separation and the stated product laws.

Run `bash cells/transfer/replay.sh fibers` for the statement audit and the raw proof with 661,379 inferences and 113 bounded inductions.
