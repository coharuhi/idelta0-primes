# Degree of the shifted trace

[Statement](statement.goal) · [Generator](../degree_scan.py) · [Audit](../audit_degree_scan.py)

A polynomial of degree at most $e$ here is a **nonzero** coefficient vector with all coefficients above $e$ zero. The [Horner trace](../horner_scan/README.md) also vanishes above $e$. If $x$ is a root and every successor state is zero, all states and hence all coefficients are zero. This rules out roots of nonzero constants.

For degree at most $e+1$, pack the successor states as a new vector. At a root the vector is nonzero and has degree at most $e$. The additional claim that it retains the other roots requires the division identity.

Run `bash cells/transfer/replay.sh degree_scan` for 180,633 inferences and 38 bounded inductions.
