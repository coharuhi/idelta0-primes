# Divide out a root

[Statement](statement.goal) · [Generator](../horner_division.py) · [Audit](../audit_horner_division.py)

Use the [shifted trace](../degree_scan/README.md) at a root $x$ of $P$ as the coefficient vector of $Q$. For another point $y$, let $u_j,v_j,r_j$ denote the states at index $j$ in the scans of $P$ at $x$, of $P$ at $y$, and of $Q$ at $y$, respectively. Bounded induction down from the terminal zero gives

$$v_j=u_j+(x+y)r_j.$$

Indeed, if the next states are $b,e,d$ with $e=b+(x+y)d$, the step uses $(a+xb)+(x+y)(b+yd)=a+ye$ in characteristic two. At two distinct roots, $u_0=v_0=0$ and $x+y\ne0$, so $r_0=0$.

The audited conclusion gives both hypotheses of the [root count](../roots/README.md) for these concrete polynomials. It assumes the relational field axioms and the four vector size conditions.

Run `bash cells/transfer/replay.sh horner_division` for 263,842 inferences and 57 bounded inductions.
