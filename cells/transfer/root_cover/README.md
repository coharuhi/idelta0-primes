# A polynomial covering all coincidences

[Statement](statement.goal) · [Generator](../root_cover.py) · [Audit](../audit_root_cover.py)

Suppose two coefficient vectors differ somewhere but agree in every block above $d$. Their [coefficient difference](../horner_difference/README.md) is a nonzero polynomial of degree at most $d$. It vanishes at every point where both vectors evaluate to the same value. Thus it meets the hypotheses of the [division argument](../horner_division/README.md) at a single degree bound, including when both vectors have nonzero higher coefficients.

If the length is positive, a separate construction supplies a nonzero constant for a vacuous covering obligation.

Run `bash cells/transfer/replay.sh root_cover` for 226,321 inferences and 50 bounded inductions.
