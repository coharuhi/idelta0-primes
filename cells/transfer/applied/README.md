# Smaller inductions for the same final-digit theorem

[Exact goal](../terminal/statement.goal) · [Independent audit](../audit_terminal.py) · [Generator](../applied.py) · [Remaining work](../terminal/README.md)

**This proof is conditional.** It uses the same hypotheses as the final-digit proof, including local properties of the stage and sample tables, reader interpretations, field and incidence data, quotient labels and numerical bounds. The construction from the original pigeon relation is still open in this version. All the changes below are in derivations internal to this theorem.

## Three changes after compacting the paths

1. **Find the first missed edit.** Given a witness to $F$ below $b$, assume there is no least such witness. Induct on $j$ with
   $$\neg\exists v<j\,(v<b\land F(v)).$$
   At the successor, a putative witness $v<j+1$ has no earlier witness because every $y<v$ is below $j$ and below $b$. Thus $v$ would be least. Take $j=b$ for the contradiction. The extra bound $v<b$ keeps the induction true for $j>b$ under the assumption. The [generator](../minimum.py) uses this argument for each coordinate of each missed edit. Each matrix mentions $F$ once.
2. **Ask two questions together.** To assert $G(a,b)$ and $G(c,d)$, quantify $x\le a+c$ and $y\le b+d$ and require $G(x,y)$ whenever $(x,y)$ is either pair. Equality substitution proves the forward direction. Instantiating at the two pairs proves the reverse. The [two applications](../joint.py) are the two readings for a product of row counts, and the two implications expressing agreement of selected columns. For the latter use $(i,j)$ and $(j,i)$ with $G(x,y)$ the implication from the bit of $x$ to the bit of $y$ at the same position. This also covers coinciding pairs.
3. **Apply a counting lemma in one cut.** Suppose a proved universal statement specializes to $H_1\to\cdots\to H_m\to B$. Under $\neg B$, put the proofs of the $H_i$ together with $\neg B$ to get the negation of the instance. Use the actual terms to introduce the dual existentials and cut once with the universal proof. This [specialization](../applied.py) still includes the whole arithmetic derivation of the lemma at each weight. It saves 89,284 trimmed strict steps here. The subsequent tree reduction already removes most of the corresponding identities.

## Checked results

Run `bash cells/transfer/replay.sh applied`. The untrimmed proof has 6,458,216 strict steps and 1,269 bounded inductions. Its target must match the [final-digit goal](../terminal/statement.goal) byte for byte.

| Trimmed proof | Steps | Bounded inductions | Sequent symbols with reuse | Largest induction matrix |
| --- | ---: | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,183,514 | 299 | 107,422,652,465 | 373,760 |
| [Set](padded-set.txt) | 666,392 | 299 | 33,634,704,062 | 373,760 |

Compared with [compact paths](../compact_paths/README.md), the maximum matrix size falls from 438,938 to 373,760 symbols and the maximum quantifier depth rises from 221 to 223. The maximum within induction matrices rises from 217 to 219. The largest formula remains 3,216,888 symbols. The [final-digit proof before both rounds](../terminal/padded-strict.txt) had a maximum matrix of 5,071,727 symbols.

## Expansion without reuse

We checked the [one-use set tree](tree-cost.txt) and the [reduced set tree](reduced-cost.txt) with the stock set checker. The second has 1,090,069 steps and 299 bounded inductions. Even in these trees formula syntax is shared. The projected sizes below count all formula occurrences in full. One token takes two bytes, excluding framing.

| Reduced tree | Steps | Sequent tokens | Rule argument tokens | Decimal size |
| --- | ---: | ---: | ---: | ---: |
| Set | 1,090,069 | 88,622,700,859 | 34,914,378,317 | 247.07 GB |
| [Strict projection](reduced-cost.txt) | 679,930,536 | 1,509,014,616,988 | 711,887,592,741 | 4.44 TB |
| [Strict projection with shorter identities](paired-cost.txt) | 579,646,473 | 1,374,829,534,894 | 577,645,956,851 | 3.90 TB |

The two strict rows are counts from the set tree. We did not emit those streams. The [individual reader lemma](../requests_lk/README.md) has passed the literal strict checker in both orders. The much larger `tree_inferences` in the trimmed reports comes from naively duplicating all uses without inserting cuts for lemmas.

To regenerate and retain the original checked proof, give `replay.sh` a fresh directory as a second argument. With the native writer and Python development headers available, these commands also reproduce both measurements. The second command needs GMP development files, builds the trimming tools if necessary and can take several minutes. It never writes a terabyte-scale proof.

```bash
bash cells/transfer/replay.sh applied /tmp/applied-proof
bash cells/transfer/project.sh applied /tmp/applied-proof
```

## When to introduce a lemma by cut

[Tree construction](../../Two-ranks/tools/tree.py) · [Other measured choices](cut-choices.txt)

The same reusable proof can give different one-use trees. The first parameter increases the cost charged for learning a lemma. The second sets a threshold on the number of repeated steps. The table uses one reduction pass and the shorter identity expansion throughout. All four set trees passed the checker before and after that pass. GB and TB count sequent and argument tokens without framing.

| Parameters | Lemmas introduced | Set steps | Inductions | Set GB | Projected strict steps | Projected strict TB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 16 | 6,847 | 1,102,342 | 299 | 314.32 | 693,544,741 | 4.622 |
| 2 36 | 4,039 | 1,090,069 | 299 | 247.07 | 579,646,473 | 3.905 |
| 3 36 | 3,267 | 1,163,956 | 299 | 240.63 | 581,172,495 | 3.880 |
| 5 90 | 2,003 | 1,438,724 | 354 | 244.84 | 634,637,145 | 4.212 |

The default 2 36 gives the fewest projected steps here. The smallest symbol count uses 3 36. Neither is known to be optimal. To reproduce any row, append the two numbers to the command for `project.sh`, for example `bash cells/transfer/project.sh applied /tmp/applied-proof 3 36`. Use the same retained input for each comparison.
