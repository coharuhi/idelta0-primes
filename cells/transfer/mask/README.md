# One mask for all sample words

[Exact goal](statement.goal) · [Statement audit](../audit_mask.py) · [LK generator](../mask.py) · [Section 12](../../Moving-digit/Moving-digit.pdf)

The conclusion is (5) for arrays satisfying local conditions. In particular there is no assumption comparing the means of any two rows or any two columns. The proof still needs an application to the actual words, holes and masks.

Use $X,H,K,q,p,P,S,N$ from the [packing lemma](../packing/README.md). Write $L=S q=Pq^2$. There are $P$ sample words and $L$ masks. For sample word $u<P$ and mask $a<L$, the old bit is $R(2u+0,a)$ and the new bit is $R(2u+1,a)$. The theorem provides the laws of exact prefix counters over the sample words, then proves there are a single mask $a$ and readings $x,y$ of the two counters there with

$$
 K x\le K y+2P.
$$

## The local hypotheses

For each $u<P$ there are an offset $o<X$ and a number $M\le H^{12}$ of representatives. Both may vary with the sample word. At this offset require the following data.

* Take the incidence, ownership and fresh-label conditions in the [packing lemma](../packing/README.md), adding $o$ to each first argument of $R$. These conditions concern the representatives for this word.
* Write $c=o+S+q+qM+M^2S$. The bits at $R(c,z)$ and $R(c+1,z)$ for $z<L$ enumerate the old and new tests in the two canonical orders below.
* Give every old mask hit a fresh label $z<L$ for which the old canonical test passes. Give every new canonical hit a fresh label $a<L$ for which the new mask test passes. The two offsets for these label relations are $c+2$ and $c+2+L$. Every used label must pass its destination test. Only positions in the source prefix of length $L$ are relevant. The two injections may use different permutations.

For a concrete XOR mask, fixing the word gives a permutation from masks to field pairs and two digits. One enumeration puts the child first and the other puts the reading first. In the actual application these permutations, restricted to hits, would supply the labels. The theorem does not assume XOR axioms or verify these permutations for the bit formulas.

## Two canonical orders

[Digit goal](../digit_step/statement.goal) · [Audit](../audit_digit.py) · [Threshold proof](../threshold.py)

Let $m_s$ count the representatives of row $s$, with the row number relative to $o$. The theorem includes the bounded prefix laws defining these counts. Put

$$
 D(x,d) \iff \exists r<K\ (r^2\le d\ \land\ K\le x+r).
$$

For $b<P$, $t<q$ and $d<q$ the old test at $(bq+t)q+d$ must imply $D(m_{S+t},d)$. For $s<S$ and $d<q$, the new test at $sq+d$ must follow from $D(m_s,d)$. The second direction permits extra successes from holes omitted by the child lists.

LK proves that $D(x,d)$ is equivalent, for $d<q$, to $q\le d+\rho(\min(x,K))$. Induction before and after the threshold gives the number of successes on the last digit. Summing over blocks gives at most $PV$ old successes and at least $W(M)$ new successes. Thus if $a_0,a_1$ count the hits of the two canonical arrays, $Ka_0\le Ka_1+2L$. The standalone digit goal takes $o=0$ and stops here.

## Choosing the column

Use the two injections to transfer the row comparison to the mask order. Maintain the sum of column totals for each array after the first $u$ words. Inserting a word increases each sum by its row count. The two final sums satisfy the comparison with allowance $2PL$. If every column failed, each would lose at least $2P+1$ after scaling by $K$, giving a contradiction since $L>0$. All counters fit the same short-sum proof because $Pq^2\le H^{12}$.

## Replay

From the repository root run

```bash
bash cells/transfer/replay.sh digit_step
bash cells/transfer/replay.sh mask
```

The second proof derives the digit comparison internally. The two checks can be run separately. The table gives measurements after removing unused steps, with repeated formulas expanded in the symbol counts. Actual replay uses shared formulas and may reuse premises.

| Proof | Strict inferences | Set inferences | Inductions | Maximum matrix depth | Strict sequent symbols |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Canonical digit orders](../digit_step/padded-strict.txt) | 738,062 | 238,520 | 103 | 148 | 13,758,478,995 |
| [Common mask](padded-strict.txt) | 884,434 | 270,830 | 126 | 148 | 17,359,727,923 |

For the common mask, the largest formula of the smaller strict proof has 272,305 symbols. The generated proof before removing unused work has 2,507,868 inferences, 526 bounded inductions and 65,024,224 text bytes. The [same size tools](../packing/README.md#checking-and-size) apply with the case name changed to `mask`.
