# Compact paths in both readers

[Goal](statement.goal) · [Generator](../compact_paths.py) · [Statement audit](../audit_terminal.py) · [Literal reader proof](../requests_lk/README.md)

This proves exactly the [final-digit statement](../terminal/statement.goal). The hypotheses and remaining work are [unchanged](../terminal/README.md). In particular, we have yet to build the local data from the original pigeon relation. The only change is inside the two reader proofs. Each path now answers a bounded query covering the six possible reads. Applying the same transformation twice avoids copying large tables inside the induction formulas.

Run `bash cells/transfer/replay.sh compact_paths`. It regenerates the reader, compares its target with the original reader goal and checks the raw combined proof of 6,544,186 strict steps including 1,269 bounded inductions.

| Trimmed proof | Strict steps | Set steps | Largest induction matrix | Largest formula | Strict sequent symbols |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Final digit](../terminal/padded-strict.txt) | 2,228,663 | [655,817](../terminal/padded-set.txt) | 5,071,727 | 20,286,917 | 158,267,406,142 |
| [Compact paths](padded-strict.txt) | 2,271,213 | [665,494](padded-set.txt) | 438,938 | 3,216,888 | 130,741,139,068 |

Both proofs use 299 bounded inductions after trimming. The maximum quantifier depth remains 221 overall and 217 in induction matrices. The table counts symbols in full and allows reuse of earlier sequents.

## Cost without reuse

We also checked both one-use set trees before and after the [local reductions](../reduce.cpp). For each tree the [cost program](../tree_cost.cpp) counts the steps and tokens that the direct translation to strict LK would emit. These are projections. Only the set trees were replayed for the combined comparison.

| Reduced tree | Checked set steps | Strict steps projected | Projected strict sequent tokens | Projected strict argument tokens |
| --- | ---: | ---: | ---: | ---: |
| [Final digit](../terminal/reduced-cost.txt) | 1,074,255 | 898,972,307 | 1,998,717,842,512 | 947,602,177,860 |
| [Compact paths](reduced-cost.txt) | 1,088,089 | 777,503,806 | 1,803,349,232,164 | 854,195,291,053 |

At two bytes per token, excluding framing, this gives 5.89 TB and 5.32 TB respectively. The compact reduced **set** tree would take 280.16 GB under the same convention. Its checked stream still shares syntax. Compare the costs before reduction for [final digit](../terminal/tree-cost.txt) and [compact paths](tree-cost.txt).

For example, run `bash cells/transfer/replay.sh compact_paths /tmp/paths-proof` with a fresh directory, then `bash cells/transfer/project.sh compact_paths /tmp/paths-proof`. For the earlier comparison use `terminal` in both commands with a different directory. The [measurement script](../project.sh) uses [tree.py](../../Two-ranks/tools/tree.py) with parameters `2 36`. The `tree_inferences` field in the trimmed reports instead describes naive duplication without lemma cuts.

The [shorter identity expansion](../requests_lk/README.md) on the same reduced tree projects to [662,741,458 strict steps](paired-cost.txt), or 4.67 TB before framing. Compile the measurement program with `-DPAIR_FIRST` to obtain this figure. Use the same reduced tree in both measurements.
