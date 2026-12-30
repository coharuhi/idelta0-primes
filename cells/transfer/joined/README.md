# Joining the short list to the long comparisons

This [conditional proof](statement.goal) places both branches on **one seed array**. The bit at position $(t,v)$ for sample index $u$ is the stored short bit $\gamma_{dw^2t+v}(u)$. A fixed address layout replaces the long marker and the separate seed address. The proof derives the links between the [paired lists](../lists/README.md) and the long grid.

## One change of test

For the directed step from sample row $l$ to row $r$ at mask $a$, suppose we have an output position $i<H$ and tests $f,g<L$ such that

* a hit in the left row implies $F_f$ accepts the unshifted sample,
* $F_f(z)\to F_g(z')$ whenever $z'$ toggles bit $i$ of $z$,
* acceptance by $F_g$ on the unshifted sample implies a hit in the right row.

These are requirements for a single-bit change. An unchanged test may instead need a direct comparison. The present theorem still requires the three conditions at every step.

Write $i$ in base $d$ to obtain the quadratic row. Put $c=c_0+2(Li+f)$. For $u<P$, the long grid stores at $k=cP+u$ the test $F_f$ on the generated word after toggling the row by the input $x$. At $k+P$ it stores the same test on the word with output $i$ flipped. The [seed lemma](../seed_action/README.md) determines the mask. The bound $P(c_0+2LH)\le C$ supplies the needed address bounds.

The [row shift](../row_shift/README.md) gives one short shift $y$ for $x$, independent of $u$. On the first side compare shifts $0,y$ using test $f$. On the other side the flipped test implies acceptance by $g$ on the same shifted seed. Compare $y,0$ using test $g$. Both pairs are available at the last stage since there are no remaining bits on which to agree. All these witnesses are constructed in LK.

What remains includes realizing the directed changes, the merge and endpoint data, the addressed table definitions and the field and reader conditions from the pigeon relation.

## Replay

Run `bash cells/transfer/replay.sh joined`. The raw proof contains 6,336,794 steps and 1,259 bounded inductions. The independent [audit](../audit_joined.py) checks the addresses, the substitutions for both tests and the direction on each side.

| Checked edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,196,946 | 299 | 156,661,823,997 |
| [Set](padded-set.txt) | 638,121 | 299 | 47,501,264,587 |

Maximum quantifier depths are 221 overall and 217 in induction matrices. The largest matrix has 5,071,727 symbols. The combined proofs use sharing. The [literal replay](../row_shift/literal.sh) covers the common shift and the change of test.
