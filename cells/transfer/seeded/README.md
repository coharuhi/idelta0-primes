# Long comparisons on the actual seed grid

The [direct interval argument](../direct/README.md) needed a mask and two implications for every related pair $x,z$. The [new statement](statement.goal) asks for a seed address, a valid quadratic row and a test number. These determine two tests $D_0(x),D_1(x)$ on the operational input $x$.

At each seed position $(t,v)$ take the bit $R(s+t,v)$, toggling it if $v=A(t)$ and bit $t$ of $x$ is one. Apply the generator to this grid. Test the resulting word for $D_0$, and the word with the selected output flipped for $D_1$. For a marked row $k$ require one order $e$ such that for every $x<U$,

$$
 R(k,x)\to D_e(x), \qquad D_{1-e}(x)\to R(k+P,x).
$$

The [seed lemma](../seed_action/README.md) supplies a common mask directly from the old bits of row $A$. Its two equivalences give precisely the old pair of implications. The public reader still has no seed argument. The full standalone lemma also proves that the XOR relation is a permutation. Only the equivalences are needed in this combined proof, since the interval induction already treats both halves.

Remaining work includes the short list and the shift comparisons joining it to these tests, the actual cell and field tables, the reference score implications and the numerical bounds. This theorem is a conditional contradiction.

## Replay

Run `bash cells/transfer/replay.sh seeded`. The raw proof contains 6,249,403 strict steps and 1,249 bounded inductions. The independent [audit](../audit_seeded.py) checks the grid and the two directions of comparison.

| Checked edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,147,657 | 292 | 149,489,070,939 |
| [Set](padded-set.txt) | 623,967 | 292 | 45,353,459,897 |

Maximum depths are 221 overall and 217 for an induction matrix. The largest matrix has 5,071,727 symbols. The literal replay for the seed lemma is separate from these shared proofs.
