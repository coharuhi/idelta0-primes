# A collision from local table properties

[Goal](statement.goal) · [Statement audit](../audit_collision.py) · [Generator](../collision.py) · [Stage formulas](../actual_cells.py) · [Two endpoint proofs](../cell_edges/README.md)

**This is a conditional moving-digit theorem.** The conclusion under the local hypotheses is exactly the matrix of [the original WPHP goal](../../../lk/certs/wphp.goal), with $n$ bound by the outermost universal quantifier. The intervening quantifiers, numerical conditions and hypotheses on the auxiliary tables still have to be discharged. The [complete LK proof](../../../primitive/README.md) uses the earlier argument.

## Which relation is used

The input rows are $R(i,h)$ with $i<2n$ and $h<n$. All auxiliary table calls use $R(2n+s,v)$ for some term $s$. Thus no boundary convention can make an input row double as an auxiliary row. The [audit](../audit_collision.py) checks this addressing in the goal, reconstructs the local implications and compares the following matrix with the one in **wphp.goal** after renaming its outer variable.

$$
0<n\ \longrightarrow\
\bigl(\forall i<2n\,\exists h<n\,R(i,h)\bigr)
\ \longrightarrow\
\exists i,z<2n\,\exists h<n\,
\bigl(R(i,h)\land R(z,h)\land i\ne z\bigr).
$$

If there is no collision, two inputs sharing a hole must coincide. Together with totality this is exactly what [padding](../padded_rows/README.md) requires. The proof never chooses a function from the input relation.

## How a stage is evaluated

Write $q=K^2=2^r$ and $Q=q^J$. The proof uses bounded formulas for these powers. The padded relation has $KQ$ rows and $AQ$ holes, with $KQ+2n\le 2AQ$ and $4A\le 3K$.

In the [earlier derivation](../applied/README.md) the stage tests were table entries. Two hypotheses supplied the initial successes and the final quotient labels. Here every mask test and each side of the numerical merge uses the same [bounded cell formula](../audit_cell_edges.py).

For a word $y$ at stage $j$, the scale is $t=2^{jr}$, digit $j$ is the test digit $d$, and digits $j+1,\ldots,J$ give the block index $b$ in increasing order of significance. Formally the test requires the cell to pass **for every** $t\le Q$, $b<Q$ and $d<q$ with that scale, $bt<Q$, and those bit matches. The universal form matters when interpreting the merge. One must be able to supply matching coordinates in order to use the implication.

1. At $j=0$ the scale must be one. Every block passes, using its own $K$ pigeons and zero shortfall.
2. At $j=J$ take $t=Q$ and $b=0$. There are no higher digits to match. The [last-digit argument](../last_digit/README.md) supplies $d$. Two surviving holes with the same quotient by $Q$ coincide by [dyadic uniqueness](../survivors/README.md). Every occupied slot therefore supplies a new quotient below $A$, which gives the required bound on $d$.

The intermediate steps use the same short counters, mask comparisons and sampling argument as before.

## What remains

The marks used to select surviving holes and the bits choosing halves are still table entries. The endpoint arguments work for any values at those entries. To use the merge one must realize them by bounded formulas, prove the numerical comparisons and the required field and incidence properties, and supply the sampling, reader and parameter conditions. Separating the addresses alone gives no such construction. In particular there is no second-order existential quantifier asserting the existence of good tables.

## Replay and size

```
bash cells/transfer/replay.sh collision /tmp/collision-proof
bash cells/transfer/project.sh collision /tmp/collision-proof --local
```

Use a fresh directory. The first command audits the statement and checks the raw proof of 6,653,877 steps with 1,312 bounded inductions. The second reproduces the trimmed reports and checks the one-use set trees before and after reduction. Omit `--local` to replay the original cut construction. It builds additional tools if needed and requires GMP development files.

| Checked edition | Steps | Bounded inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,237,956 | 305 | 109,015,814,595 |
| [Set](padded-set.txt) | 681,551 | 305 | 34,135,563,312 |

The largest induction matrix has 374,264 symbols. Maximum quantifier depth is 223 overall and 219 in induction matrices. Compared with [the previous conditional proof](../applied/README.md), adding the padded cells and deriving the collision costs 54,442 trimmed strict steps and six inductions.

## Leaving hypotheses in context

Take a one-sided lemma sequent $D,\Gamma$. Suppose none of the formulas in $D$ is used as a principal formula on any path from a call to the common cut. Suppose also that no variable free in $D$ needs to be generalized along those paths. One can then prove

$$D,\ \forall\vec x\,\bigvee\Gamma$$

and use the dual of the quantified disjunction to supply $\Gamma$ at each call. The cut restores $D$ once. For example, a large hypothesis about a counter can stay on the proof side of the cut while the smaller conclusion is used several times. The usual construction put the entire hypothesis inside the learned formula, requiring a proof of its identity at each call. A strict identity expands recursively down to atoms.

The [writer](../open_cuts.py) visits the paths, including introductions of other lemmas. It closes the disjunction over the free variables that would cross an eigenvariable rule. A fresh vacuous binder distinguishes each lemma from ordinary formulas. The checker still verifies each inference and all eigenvariable conditions. No lemma rule is added to LK.

With the same 4,094 selected cuts, the [new set tree](local-tree-cost.txt) uses 1,163,900 inferences. The [reduced tree](local-reduced-cost.txt) has 925,884 inferences and 305 bounded inductions. Both passed the stock set checker with shared formula syntax. Here are the costs for the reduced tree, counting all occurrences at two bytes per symbol before framing.

| Local cuts | Steps | Sequent symbols | Rule argument symbols | Decimal size |
| --- | ---: | ---: | ---: | ---: |
| Set | 925,884 | 43,556,690,726 | 15,055,963,952 | 117.23 GB |
| [Strict projection](local-reduced-cost.txt) | 472,499,648 | 1,054,543,702,759 | 494,828,176,863 | 3.10 TB |
| [Shorter strict identities](local-paired-cost.txt) | 402,799,359 | 959,216,698,756 | 399,461,773,162 | 2.72 TB |

For the same statement and the same shorter identity expansion, this saves 182,297,995 strict inferences and about 1.22 TB (31%) compared with the calculation below. The strict tree costs are projections. On the reduced tree, the [literal writer](../../Two-ranks/literal/strict.py) in counting mode and the [C++ counter](../tree_cost.cpp) agreed on all three counts for the shorter identity expansion. The [two-endpoint lemma](../cell_edges/README.md) has passed literal strict and set replays with the local construction. Its 4,082,116 strict steps agree with the corresponding projection.

## Comparison with full universal closure

The [one-use set tree](tree-cost.txt) uses 4,094 cuts to share lemmas by logical inference. [After reduction](reduced-cost.txt) it has 1,127,301 steps, with each nonfinal step used once. Both checked trees still share formula syntax. Counting each occurrence in full at two bytes per symbol, excluding framing, gives the following costs.

| Reduced tree | Steps | Sequent symbols | Rule argument symbols | Decimal size |
| --- | ---: | ---: | ---: | ---: |
| Set | 1,127,301 | 91,747,781,718 | 36,304,560,427 | 256.10 GB |
| [Strict projection](reduced-cost.txt) | 686,312,882 | 1,521,402,160,899 | 716,943,777,695 | 4.48 TB |
| [Shorter strict identities](paired-cost.txt) | 585,097,354 | 1,386,505,761,620 | 581,990,311,828 | 3.94 TB |

The two strict tree rows are projections. The generator does not write those terabyte streams. The separate padding and dyadic uniqueness lemmas have passed the fully expanded strict checker.
