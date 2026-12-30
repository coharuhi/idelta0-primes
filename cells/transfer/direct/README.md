# Comparing operational hits directly with the scores

This [conditional contradiction](statement.goal) removes the copy of the test rows at $g,g+P$ from the [previous proof](../shifted/README.md). Only the original addresses $k,k+P$ occur. For the background, design row $i$ and test $f$, let $D_0(z),D_1(z)$ be the tests of the [two generated words](../row_pair/README.md) with free input $z$. A marked row supplies this data and a mask $m<U$. For one order $e$ and every $x,z<U$ with $z=x\mathbin{\mathrm{xor}}m$ it supplies

$$
 R(k,x)\to D_e(z), \qquad D_{1-e}(z)\to R(k+P,x).
$$

The [public key construction](../long_tests/README.md) then gives one key for the whole comparison. No slice index enters its construction. Write $p=H^4$, $P=p^2$ and $U=pP$. A direct position $z=jP+y$ has slice $j<p$ and local position $y<P$.

## Two interval inductions

Let $F,G$ count hits at $k,k+P$, respectively. For any prefix count $C$, use $\Delta C$ for its increment across the relevant interval. In LK every inequality is written with positive terms on both sides.

1. Inside one slice, let $Q_0,Q_1$ count the two sets of correct predictions in that slice. Match an interval of hits with an interval of predictions, both of dyadic length $s$, by XOR on local indices. Then
   $$
   \Delta F+s\le \Delta G+\Delta Q_0+\Delta Q_1.
   $$
   For a single input the two correct answers can switch order. They dominate the first hit and the complement of the second hit. For a longer interval the top mask bit decides how to match the halves. The intermediate counts cancel.
2. Let $T$ count certified slices. Match $sP$ hits with $s$ whole slices. If $E$ is the error allowance per slice, then
   $$
   \Delta F\le\Delta G+sE+P\Delta T.
   $$
   At $s=1$, the first induction applies to all $P$ positions. At score at least $P+E$ the polynomial hypotheses give the isolating evaluation, so the slice is certified. Its score is at most $2P$. Otherwise the term $E$ covers the excess. For $s>1$, split into two intervals of $sP/2$ inputs, once again matching the halves by the top mask bit.

Taking $s=p$ in the second inequality shows that an excess above $2pE$ forces more than $r$ certified slices when $Pr\le E$. The [LK derivation](../aligned.py) keeps only prefix readings at the endpoints and middle. It never forms a list of permuted inputs or a new row of hits.

The field interpretation, the public score implications, the masked operational comparisons, the short seed construction and the remaining local conditions still need to be supplied from the pigeon relation.

## Replay

Run `bash cells/transfer/replay.sh direct`. The raw proof contains 6,238,871 strict inferences and 1,246 bounded inductions. The [audit](../audit_direct.py) checks both orientations with one common mask.

| Checked edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,139,624 | 289 | 149,148,982,393 |
| [Set](padded-set.txt) | 620,542 | 289 | 45,199,629,793 |

The maximum quantifier depth is 221 overall and 217 in induction matrices. The largest matrix has 5,071,727 symbols. These proofs use sharing. No fully expanded combined tree was replayed.
