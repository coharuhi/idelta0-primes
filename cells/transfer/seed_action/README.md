# A seed row acts by XOR

Write $U=p^3$ with $p=H^4$. Assume only that $U$ is the least positive number with floor logarithm $w$. The [statement](statement.goal) proves two facts.

* For any $m$, each $x<U$ has a unique partner $z<U$ under the [divisor definition of XOR](../xor_shift/README.md). The reverse pair is matched too.
* Let $A$ be the selected quadratic row. The background seed has bit $R(s+t,v)$ at position $(t,v)$. There is **one** $m<U$ such that, for every $x<U$ and its partner $z$, the following two ways to evaluate a test agree. This holds simultaneously for every test number and for both choices of whether to flip the selected output.

The first evaluation toggles the seed at $(t,A(t))$ by the bit $x_t$. The second replaces that row by $z$ and leaves the other positions alone. Both read each quadratic row of the resulting grid, apply the same bit rule to that row, form a word, optionally flip the selected output, and apply the test.

## Proof

Halving gives existence of a partner, using the [four possible half pairs](../xor_shift.py). To compare the definitions of a bit, bounded induction gives a proper divisor of $U$ at each index $j<w$, namely the least positive number of logarithm $j$. At this place the quotient bit agrees with the indexed bit used by the generator. Uniqueness follows by agreement of all indexed bits, using the [binary separation proof](../book.py).

Pack the old bits $R(s+t,A(t))$ into $m$ using the bounded digit construction. At each position of row $A$ the new bit is exactly $z_t$. Elsewhere the old bit remains. Applying this comparison at all positions of any other row gives the same row input on both sides. The equivalence passes through the common bit rule, the optional flip and the final test.

## Replay

Run `bash cells/transfer/seed_action/literal.sh` to stream every formula and sequent of the [checked literal proof](strict.txt) into the stock strict checker. The input is a compressed one-use set tree. The script audits the external target and compares the emitted target with its independent expansion.

| Checked edition | Steps | Inductions | Sequent symbols |
| --- | ---: | ---: | ---: |
| [Strict with reuse](padded-strict.txt) | 88,601 | 16 | 177,560,545 |
| [Set with reuse](padded-set.txt) | 33,840 | 16 | 74,149,680 |
| [One-use set tree](tree.txt) | 57,303 | 16 | 227,906,590 |
| [Literal strict tree](strict.txt) | 1,972,509 | 16 | 1,007,051,414 |

The literal stream also contains 441,919,788 rule argument tokens. To regenerate the original strict derivation from the arithmetic inputs run `bash cells/transfer/replay.sh seed_action`. It has 208,022 inferences before trimming. The shared strict proof has maximum quantifier depth 37 overall and 24 in induction matrices.
