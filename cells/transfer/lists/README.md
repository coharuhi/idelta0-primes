# Putting the short list into the combined proof

The [statement](statement.goal) adds the [paired shifts and public short keys](../sample_steps/README.md) to the [long comparison on the seed grid](../seeded/README.md). Take $P=p^2$, $L=p^4$, $T=dw^3$ and $Y=2^T$ using the least logarithm witness.

## Which rows are available?

At step $i\le T$ a pair of shifts $y,z<Y$ is available exactly when their bits agree from position $i$ onward. For test $f<L$, write

$$
 g=g_0+4\bigl(L(Y(Yi+y)+z)+f\bigr).
$$

The four rows at $g,g+1,g+2,g+3$ store the two stage-$i$ test values and the same two values with the last added bit toggled. The pointwise table hypothesis specifies these values directly by the generator. One size bound $g_0+4LY^2(T+1)\le C$ suffices for code bound $C$.

At zero the proof derives equality of the two shifts. For $i+1$ it constructs both earlier pairs, proves their address bounds and transfers the two pointwise comparisons to the stored values.

## Which keys can the reader use?

Every $h<LY$ is a public short key. For each stage and key, both sides have the polynomial conditions, the two implications from prediction correctness to the reference score and the required agreement with the edit. The proof constructs the key $Ly+f$ on the first side and $Lz+f$ on the second. The side already determines the orientation. With $LY\le C$ and $2PLY\le N$ the two controls and their advice digits fit the short reader of size $N$.

There is no additional predicate marking the short rows, no assumed assignment to public keys and no assumed pairing of the preceding shifts. This remains a conditional result. In particular it still assumes the comparison links between the final list and the long grid, and the interpretations of the addressed tables and field data.

## Replay

Run `bash cells/transfer/replay.sh lists`. The raw proof contains 6,308,998 strict inferences and 1,254 bounded inductions. The independent [audit](../audit_lists.py) reconstructs the address layout, tail agreement, table values, key ranges and edit conditions.

| Checked edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,181,803 | 296 | 155,120,972,565 |
| [Set](padded-set.txt) | 632,104 | 296 | 46,958,902,189 |

Maximum quantifier depths are 221 overall and 217 in induction matrices. The largest matrix has 5,071,727 symbols. These results use sharing.
