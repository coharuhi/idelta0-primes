# Choosing representatives by two bounded minima

[Statement](statement.goal) · [Generator](../slots.py) · [Independent reconstruction](../audit_slots.py) · [Application to the padded cells](../cell_slots/README.md)

Let $K$ be a cutoff, $N$ a bound on holes and $U>0$ the number of possible tables. All three are arbitrary integers in the language of arithmetic. The set of eligible holes is given by $h<N$ and $R(UK,h)$. In table $s<U$, position $i<K$ marks a hole $h$ if $R(sK+i,h)$. A position can use a marked eligible hole only if no earlier position in the same table marks it.

A length $l\le K$ is attainable if some table supplies a usable hole at each position $i<l$. There is no requirement that the holes be coded in a list.

The proof finds the maximum attainable length $a$ by bounded induction. Length zero works even if $N=0$. Choose the least table attaining $a$. At each $i<a$, choose the least usable hole in that table. The first minimum is taken before the position is considered, so the choices at different positions all use the same table. The ban on earlier marks gives distinctness.

For any digit $d$, the existence of an attainable length $l$ and $r<K$ with $r^2\le d$ and $K\le l+r$ is equivalent to the same test with $l=a$. This follows by increasing $l$ to $a$ in one direction and using the chosen maximum in the other.

Run `bash cells/transfer/replay.sh slots` for the raw strict proof of 3,238 inferences with four bounded inductions.
