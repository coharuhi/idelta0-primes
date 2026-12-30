# Horner evaluation by bounded induction

[Statement](statement.goal) · [Generator](../horner_scan.py) · [Audit](../audit_horner_scan.py)

Use the [vector representation](../field_vectors/README.md) with $p=2^v$ and $vc<d$. The bit relation supplies $c$ coefficients, with the constant coefficient first. At a field point $x$ the proof constructs a trace $w<2^d$ whose blocks satisfy

$$r_c=0,\qquad r_j=a_j+x r_{j+1}\quad(j<c).$$

The zero extension supplies the last state. Bounded induction on the distance from the end gives the trace, then a second induction shows that any two traces give the same $r_0$. The algebraic assumption is an explicit relational field of characteristic two. The proof uses no polynomial axioms.

Run `bash cells/transfer/replay.sh horner_scan` for 189,582 inferences and 40 bounded inductions.
