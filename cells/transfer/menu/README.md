# Moving digit in primitive LK, with separate menu indices

[Exact statement](statement.goal) · [Proof](../menu.py) · [Statement audit](../audit_menu.py) · [Paper](../../Moving-digit/Moving-digit.pdf)

The [next proof](../unshift/README.md) also handles the change from mask order to field order. Under numerical guards it gives arithmetic counters and proves that a list of local conditions on finite tables implies $0<0$. The relation symbol represents the tables. The next major task is to interpret them by bounded formulas in the original pigeon relation and establish these conditions under the no-collision hypothesis. The [complete WPHP proof](../../../primitive/README.md) still uses the earlier argument.

## What runs in a single proof

* [The merge](../packing/README.md) uses actual prefix sums and one representative at a time. The ordinary and exceptional readings are separated below.
* [The masks](../mask/README.md) are chosen locally, one per merge. [The induction](../drift/README.md) tracks the unmasked counts and forces a large change on a single tick.
* [The paired seed comparisons and the free row](../freed/README.md) give an advantage on one of two domains. The reader can use a separate menu index for that comparison.
* [The agreement estimate and isolation](../isolate/README.md) produce identifying evaluations. One [division argument](../division/README.md) deals with polynomial differences in the merge, isolation and recovery.
* [The packed advice](../selector/README.md) determines the short polynomial or [all long columns](../through/README.md). Two [guarded readers](../conflict/README.md) provably miss a prefix edit. The proof constructs a description doing that edit, a contradiction.

Earlier intermediate statements in these links are useful for reading the argument. They have their own replays. The combined proof constructs all the needed implications directly, using four arithmetic input proofs. No assumption imports the conclusion of an earlier replay.

## Which indices fit?

Section 5 calls for a menu of tests fixed before choosing the bit. A comparison in the proof may depend on the very bit under construction. Using its memory address as the transmitted description would obscure this requirement. In the [version with identical addresses](../geometry/statement.goal), every marked address would also have to fit in the reader's description.

The last two parameters now specify **operational** marks $m',l'$, while $m,l$ mark **menu** entries. Start with the [division version](../division/README.md), replace the merge condition as below and use the following quantifier order in place of its test assignment.

* Use $m',l'$ in the [paired-list and free-row hypotheses](../freed/README.md). At level $i+1$, every marked pair $g$ gets two witnesses $h_0,h_1<U$ marked by $R(m+i+1,h_s)$. Use the actual rows $g,g+2$ with the prediction table for $i,h_0,0$ and the actual rows $g+3,g+1$ with the table for $i,h_1,1$. Each orientation thus needs to transmit only one shift.
* For every $k$ with $R(l',k)$, there is some $h<U$ with $R(l,h)$. Compare the rows $k,k+P$ using the predictions for $h$. The same $h$ must work for all $p$ slices. Each free-row reading can use its own entry in the menu of four-bit tables.
* Apply the value, projection and description-size requirements to the menu entries. The reader formulas themselves have no $m',l'$ parameter. Verifying that the positive candidate tables really can be fixed in the right order remains part of the interpretation.

## Ordinary and exceptional readings in the merge

[Standalone goal](../factor_merge/statement.goal) · [Proof](../factor_merge.py) · [Audit](../audit_geometry.py)

The bound $N$ now applies to ordinary labels alone. Use $qN\le P$ and $d\le H$. For each pair $i<j$ of representatives supply some polynomial index $f$ of degree at most $d$ in the [nonzero family](../division/README.md). For $x,u<p$ and $t<q$ the row is $(xp+u)q+t$. At a point $x$ outside the zero set, a joint hit must receive a fresh label below $N$ at the old pair offset. At zeros no such condition is required. In the intended field application $N=P/q$. Label an ordinary coincidence by $x$ and the high bits of the product of $u$ with the nonzero difference. Those positions where the difference vanishes need a separate argument.

Over one block of $q$ rows the common count can increase only at the unique reading of $j$. Outside the zero set that increase also increases the occupied-label count. At a zero it costs at most one regardless of $q$. Induct first over the $q$ readings, then the $p$ multipliers and then the $p$ evaluation points. The resulting bound is $N+p\#Z(f)\le N+pH$. Multiplication by $q$ gives $P+qHp$ as required for the quadratic merge.

## Reproduction and sizes

From the checkout root run the first command for the entire local argument. The remaining two cases isolate earlier statements.

```bash
bash cells/transfer/replay.sh menu
bash cells/transfer/replay.sh factor_merge
bash cells/transfer/replay.sh geometry
```

The script generates and checks a strict proof against the external statement. On one local run the combined generator took 36 seconds and the checker 10 seconds, excluding compilation. The generated proof contains 5,955,006 inferences, 1,214 bounded inductions and 157,005,612 text bytes. The table gives trimmed results. Every formula occurrence contributes its full symbol count to the final column, with premise reuse retained and rule arguments excluded.

| Proof | Strict steps | Set steps | Inductions | Strict sequent symbols |
| --- | ---: | ---: | ---: | ---: |
| [Exceptional readings](../factor_merge/padded-strict.txt) | 747,502 | [241,094](../factor_merge/padded-set.txt) | 99 | 13,839,532,141 |
| [Common addresses](../geometry/padded-strict.txt) | 2,041,501 | [575,000](../geometry/padded-set.txt) | 281 | 145,180,856,027 |
| [Separate menus](padded-strict.txt) | 2,041,835 | [575,041](padded-set.txt) | 281 | 145,150,617,154 |

In the last proof the largest formula has 20,286,917 symbols and the largest induction matrix 5,071,727. Maximum quantifier depths are 221 overall and 217 in a matrix. The set edition has 43,781,895,651 sequent symbols with premise reuse. Blindly duplicating premises would give 531,289,862,230,402,976 strict sequent symbols. This figure is computed from the dependency graph. A fully unshared proof of this size was never generated or checked.
