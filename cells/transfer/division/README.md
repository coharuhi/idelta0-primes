# Dividing out the roots

[Local contradiction](statement.goal) · [Proof](../division.py) · [Statement audit](../audit_division.py) · [Previous formulation](../conflict/README.md)

This version derives the two polynomial degree estimates for the readers from one elementary division condition. It also derives the $pd$ allowance in the agreement estimate. The previous contradiction used separate labels for the roots of candidate differences and for agreements of different coefficient vectors.

## Which algebra is used?

Write $D_i(f)$ for $R(D+i,f)$ and $Z(f,x)$ for $R(Z+f,x)$, with new offsets $D,Z$ appended to the parameters. The old column label offset $G$ is dropped. Use $f<U$, $x<p$. The intended meaning of $D_i(f)$ is that $f$ is a **nonzero** polynomial of degree at most $i$. The proof uses just the following two properties of this family.

1. If $D_0(f)$ then no $Z(f,x)$ holds.
2. For $i<d+r$, if $D_{i+1}(f)$ and $Z(f,x)$, then there exists $g<U$ with $D_i(g)$ such that $Z(f,y)$ implies $Z(g,y)$ whenever $y\ne x$.

The [root count](../roots/statement.goal) follows by induction. On the prefix ending just before $x$ the count for $f$ is at most that for $g$. On later prefixes it can exceed that for $g$ by at most one. The zero-root case is handled separately. There is no assumption of a list of roots.

## The two applications

**[Isolation](../factor_isolation/statement.goal).** For each candidate all its root flags must lie in the zeros of some $D_d$ polynomial. Thus a repeated candidate accounts for at most $d$ list positions. For two distinct active candidates require a $D_d$ difference polynomial. Equal correctness bits must have fresh labels below $P$ on the first $P$ positions, and on the second copy at $P+xp+u$ whenever $x$ is not a root. Use the same agreement label offsets as before. In a field interpretation a nonzero difference at $x$ makes multiplication a permutation. On the agreeing half one can retain $x$, the high bits of the product and the copy bit. At a root one can label the first copy by $x,u$.

The proof counts the labeled positions. It then uses a second count over $x$ and an inner count over $u$. At most $p$ additional agreements are possible at each root. This gives $P+pd$ for the whole comparison, including the unlabeled positions.

**[Column recovery](../rank_roots/statement.goal).** For each pair of distinct vectors in a column require a $D_r$ polynomial vanishing at every $y$ where both fit the same polynomial index. If both vectors passed, each of the $r+1$ ranks would have a root. Divide out the root at the first remaining rank. Every later rank still has a root since one $y$ cannot have two prefix counts. Induction would leave a degree-zero polynomial with a root. This proof needs no label table for the columns.

## Checking

Run from the repository root. Each name is a separate replay.

```bash
bash cells/transfer/replay.sh roots
bash cells/transfer/replay.sh factor_isolation
bash cells/transfer/replay.sh rank_roots
bash cells/transfer/replay.sh division
```

| Trimmed derivation | Strict inferences | Set inferences | Bounded inductions | Expanded strict sequent symbols |
| --- | ---: | ---: | ---: | ---: |
| [Root count](../roots/padded-strict.txt) | 214,723 | 84,004 | 30 | 1,395,694,730 |
| [Isolation](../factor_isolation/padded-strict.txt) | 851,638 | 266,808 | 111 | 80,307,725,315 |
| [Column recovery](../rank_roots/padded-strict.txt) | 346,229 | 122,937 | 42 | 7,239,860,487 |
| [Combined](padded-strict.txt) | 2,014,630 | [564,283](padded-set.txt) | 277 | 144,941,728,377 |

The combined generated proof has 5,912,014 steps, 1,209 bounded inductions and 155,804,423 bytes. The trimmed strict proof has the same maximum matrix depth (217) and largest formula (20,286,917 symbols) as the previous version. The sequent totals expand formulas fully while retaining premise reuse. A naive full tree expansion would have about $5.30\cdot10^{17}$ strict sequent symbols.

The construction of the field and the verification of the two algebraic conditions remain open in this translation. As in the previous version, the relation codes local data. The proof does not yet start from the pigeon relation in the final WPHP goal.
