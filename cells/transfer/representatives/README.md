# Representatives and the converse bound

[Statement](statement.goal) · [Generator](../representatives.py) · [Independent statement audit](../audit_representatives.py)

Let $E$ be the set of holes $h<N$ satisfying one row of $R$. Work in the short counting frame with height parameter $H$. Assume $l\le K\le H$ and $d\le H$, and put $p=H^4$. The cutoff $K$ limits how many distinct members we try to exhibit. The bound $N$ on the holes need not be short.

## The count and the choice rule

For a point $s<p$, the color of $h$ is the least $z<p$ marked in the row for $(h,s)$, if such a mark exists. Call a color occupied if a member of $E$ has that color. The proof constructs a counter $C_s(z)$ for the occupied colors strictly below $z$. Its totality, bound, uniqueness, initial value and successor law are part of the conclusion.

Position $i$ can use a member with color $z$ if $C_s(z)=i$ and no earlier position marks that member. The maximum length $a\le K$ of an initial segment filled at one point exists. The [bounded choice rule](../slots/README.md) picks one distinct member at each position below $a$. The digit test is equivalent to the existence of $r<K$ with $r^2\le d'$ and $K\le a+r$, for any test digit $d'$.

## Why this count cannot be too small

For this direction assume the [division conditions](../avoid/README.md), existence of colors, and that for each pair of different holes the points giving them the same color are covered by the roots of a code of degree at most $d$. Proving those algebraic properties of the intended field implementation is a separate task.

Give any $l$ rows that each mark at least one member of $E$, with distinct least such members. Then $l\le a$.

1. At one [evaluation point](../colours.py) those $l$ members all have different colors. The proof finds this point by counting the union of the exceptional sets.
2. Count the colors used by the first $j$ proposed members. The [fresh label argument](../labels.py) gives at least $j$ colors. Every one of them is occupied in the whole cell.
3. For any $i<l$ some occupied color has exactly $i$ occupied predecessors. Otherwise [induction on the prefix](../colour_count.py) would keep every reading at most $i$. The uniqueness of the prefix value and the use of the least color ensure that the member at this position was never marked earlier. Thus length $l$ is attainable.

All predicates are bounded. The selected family is expressed by rows of the free relation, so the proof can be instantiated with a bounded definition. No list of $l$ holes or list of polynomials is supplied. The theorem concerns representatives in one cell. It does not assert WPHP.

Run `bash cells/transfer/replay.sh representatives` to check the statement and 1,198,621 raw LK inferences with 258 bounded inductions.
