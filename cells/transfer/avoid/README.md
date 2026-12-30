# A point avoiding all exceptional pairs

[Exact goal](statement.goal) · [Generator](../avoid.py) · [Independent statement audit](../audit_avoid.py)

Use the short counting frame with logarithmic parameter $H$. Let $l,d\le H$ and $p=H^4$. For each pair $i<j<l$ there is a bounded test on $s<p$. Assume that all points failing this test are roots of some polynomial of degree at most $d$. The witness may depend on the pair.

The polynomial data here consist of a predicate on codes and degree bounds and a predicate saying that a code has a root at a given point. The two assumptions on these predicates are explicit. A code at degree zero has no roots. A code at degree $e+1$ with a root $x$ admits a code at degree $e$ retaining every root different from $x$, for each required $e$. The [root argument](../roots.py) derives the bound of $d$ roots from these assumptions.

The conclusion is that some $s<p$ passes all the pair tests. For fixed $j$, the proof counts the points failing at some $i<a$ as $a$ increases to $j$. When $i=a$ is added, the count increases by at most $d$. The second count ranges over previous values of $j$, and each new value adds at most $ld$ points. At most $l^2d\le H^3$ points fail overall. Since the frame has $0<h<H$, this leaves a point below $p$. Each use of a polynomial witness is local to one step. No list of witnesses is assumed.

Run `bash cells/transfer/replay.sh avoid` to reproduce the raw proof of 808,316 inferences and 165 bounded inductions.
