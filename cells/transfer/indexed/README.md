# The local contradiction with a public long-test reader

[External goal](statement.goal) · [Proof](../indexed.py) · [Statement audit](../audit_indexed.py) · [Earlier formulation](../unshift/README.md)

The combined proof now **constructs the public key for a long comparison**. Its arithmetic bound replaces the old predicate for long menu membership. The result is a conditional contradiction in primitive LK. Constructing the local data from the original pigeon relation is still open.

## What changed

Use the [previous proof](../unshift/README.md) with the following changes. Write $p=H^4$, $P=p^2$ and $U=p^3$. A free input has $w$ bits, so $U=2^w$, and the tested word has $H$ bits, so $X=2^H$. Both use the least-number formulation of the floor logarithm. Take positive $w,d$ with $H\le d^3$. There are $L=p^4$ tests. The free-input width here has its own variable, separate from the number of mask steps.

* Every long menu key below $M=2LHX^4$ is available. The relation still marks operational rows. The arithmetic conditions require $M$ to fit below the code bound, with $(BX)M\le N$ for the long reader's advice unit $BX$ and state bound $N$. The proof derives the reader's room condition for every individual key.
* For every key below $M$ supply the polynomial conditions at each long offset and the two [public correctness implications](../ledger/README.md). These use the [explicit arithmetic reader](../long_tests/README.md) and its test family, with no free seed in the public query.
* A marked operational row supplies an address $g$, the two directed relabellings of the earlier proof, a seed address, the three row digits and a test number. In one order the two rows $g,g+P$ satisfy the [directed comparisons](../ledger/README.md) with the generated word and its flip. The record contains no menu index.

The [slice lemma](../ledger/README.md) constructs one key that works for all slices. Together with the public polynomial conditions it gives the former assignment conclusion. The proof uses that result in the merge, sampling, recovery and missed-edit derivation. The short branch is unchanged.

## What remains

The public correctness implications link the reference bits to a chosen bit rule. The actual field interpretation must still justify them and the conditions on competing polynomials. The operational comparisons, the short seed list and the underlying cell and field data also have to be realized. This calculation uses the technical doubling variant, with $p^2$ sample indices and a single short polynomial.

## Replay

Run `bash cells/transfer/replay.sh indexed`. The raw proof contains 6,206,285 inferences and 1,252 bounded inductions. Both trimmed streams were verified against the independently reconstructed statement.

| Edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,116,660 | 295 | 148,538,865,178 |
| [Set](padded-set.txt) | 607,045 | 295 | 45,072,353,485 |

The largest induction matrix is 5,071,727 symbols. Maximum quantifier depths are 221 overall and 217 in a matrix. These are measurements of proofs with shared formulas and reusable sequents. The fully expanded combined tree has not been replayed.
