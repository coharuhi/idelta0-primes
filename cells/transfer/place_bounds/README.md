# Products and rounding for binary places

[Statement](statement.goal) · [Generator](../place_bounds.py) · [Audit](../audit_place_bounds.py)

Write $P(i,u)$ when $u$ is the least positive number whose floor logarithm is $i$. The proof establishes $P(0,1)$, closure under doubling, and $P(i,u) \land P(j,v)\to P(i+j,uv)$. For every $x>0$ it also finds $i<x$ and $t\le x$ with $P(i,t)$ and $x<2t$ by induction and division by two.

This strengthens the [product identity](../place_products/README.md) by constructing the product place itself. All quantifiers in the induction matrices are bounded. Run `bash cells/transfer/replay.sh place_bounds` for 143,560 raw inferences and 26 bounded inductions.
