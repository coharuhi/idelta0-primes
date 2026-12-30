# The two mask orders in the merge

The [checked implication](statement.goal) replaces the two assumed injections on successful masks in [the previous version](../windowed/README.md). Each fixed sample now has an explicit translation to the numerical order needed by the local merge.

Let $q=K^2$, $P=p^2$ and $N=Pq^2$. The new arithmetic assumptions are $N=2^w$, $w=D+r$ and $r\le D$ for a window of width $w$ and pitch $D$. The intended digit has $r$ bits. The proof here does not require $q=2^r$ yet.

In increasing physical order a window contains the current digit, the field pair and the next digit. On the first side the [position map](../layout/README.md) reads the current digit as the units. On the second side it reads the next digit as the units. In either case the field pair is most significant.

## What is assumed for one sample

For each merge $j$ and sample $u$, the [statement audit](../audit_ordered.py) specifies a generated word $x$, a table offset and a representative count. There are four incidence conditions and two links between the numerical test rows and the shortfall tests, as in the earlier merge. The other two conditions concern a word $y$ with the window prescribed by $b<N$ and all outside bits as in $x$.

* In the first order, $F_j(y)$ implies a hit in the old numerical row at $b$.
* In the second order, a hit in the new numerical row at $b$ implies $F_{j+1}(y)$.

These conditions refer only to the stage predicates and the numerical rows. They do not mention XOR, matching labels or counts of masks.

## What is proved

The [placement lemma](../placement/README.md) stores the window of $x$ as $m$ in the appropriate order. A toggle by $a$ prescribes $b=a\mathbin{\mathrm{xor}}m$. On the first side a sampled hit supplies $y$. Binary separation identifies the generated word in that hit with $x$. On the second side the proof constructs $y$ before applying the implication.

The [dyadic interval argument](../xor_shift/README.md) now compares the two counts on each side. The two shifts can differ, and each is chosen before all masks on that side. The subsequent averaging still selects one common mask across the samples.

The endpoint still assumes a labelling of the successful masks. The underlying stage, sample, reader and field tables and the parameter bounds also remain to be supplied from the pigeon relation.

## Replay

Run `bash cells/transfer/replay.sh ordered`. The raw strict proof checks 6,421,754 steps and 1,269 bounded inductions.

| Edition | Steps | Inductions | Sequent symbols with reuse |
| --- | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,228,124 | 300 | 158,088,466,466 |
| [Set](padded-set.txt) | 656,031 | 300 | 47,953,942,940 |

The maximum depths are 221 overall and 217 in induction matrices. The largest matrix has 5,071,727 symbols. Only the separate layout and placement results have literal replays here.
