# From an XOR mask to an actual free row

[Exact goal](statement.goal) · [Proof](../unshift.py) · [Statement audit](../audit_unshift.py) · [Paper](../../Moving-digit/Moving-digit.pdf)

**This is one conditional LK proof from local table properties to a contradiction.** It extends the [separate menu proof](../menu/README.md) by permitting each seed to give a different order of the long comparison. All the previous counting, recovery and missed-edit arguments are included. The original pigeon relation still has to be used to construct the tables and prove the local conditions. The [complete proof](../../../primitive/README.md) follows the earlier argument.

## Why change order?

The paired shifts of Section 5 compare entire columns. For a fixed XOR mask $z$ on the free row, use the same shift on every seed. But if seed $u$ starts with row $s_u$, the resulting free row is $\omega=s_u\oplus z$. The long polynomial reader takes $\omega$ in the order of its field coordinates. Identifying its index with $z$ directly would in general give the wrong slice. We can put each row back in field order before doing any of the polynomial comparisons.

## Exact change to the hypotheses

Use the [menu hypotheses](../menu/README.md) with one change to the long assignment. Here $P=p^2$, $D=p^3$ and $U$ bounds codes. For every marked operational row $k<U$, give a marked menu index $h<U$, an address $g<U$ and a label offset $a<U$. Require the prediction and polynomial conditions for all $p$ slices using the **same** menu entry $h$ and the two rows $g,g+P$. Impose just two [fresh label](../packing/README.md) conditions.

* At offset $a$, every success of $k$ gets a fresh label below $D$ and every label used in the $D$ positions is a success of $g$.
* At offset $a+D$, every success of $g+P$ gets a fresh label below $D$ and every label used in the $D$ positions is a success of $k+P$.

For the intended masks send $z$ to $s_u\oplus z$ in the first condition and $\omega$ to $s_u\oplus\omega$ in the second, restricting each map to successes. The offsets and row addresses are internal to the construction. Only the menu index and evaluation data need fit in the description.

The proof applies the mask transport argument twice on the domain of size $D$. Writing $C(i)$ for the count of row $i$, we obtain

$$
 C(k)\le C(g),\qquad C(g+P)\le C(k+P).
$$

Thus any strict excess in mask order survives in field order. The proof then proceeds to find more than $r$ good slices and recover the long word. The short branch is unchanged.

## Check and size

Run `bash cells/transfer/replay.sh unshift` from the checkout root. The full generated strict stream has 5,987,710 inferences, 1,222 bounded inductions and 157,893,338 text bytes. On one local run generation took 40 seconds and the checker 9 seconds. The following numbers are after trimming. Both trimmed streams were checked against the same external statement.

| Calculus | Inferences | Bounded inductions | Maximum matrix depth | Sequent symbols with premise reuse |
| --- | ---: | ---: | ---: | ---: |
| [Strict](padded-strict.txt) | 2,062,382 | 289 | 217 | 145,426,904,027 |
| [Set](padded-set.txt) | 577,391 | 289 | 217 | 43,838,062,396 |

The largest formula has 20,286,917 symbols. The largest induction matrix has 5,071,727 symbols. Maximum quantifier depth is 221. Sequent totals count every formula occurrence in full and exclude rule arguments. Duplicating every earlier inference for every use would give 532,011,371,481,266,064 strict sequent symbols. This is a calculation on the dependency graph. No tree of that size was replayed.

## Checked set tree with cuts

[Tree with shared syntax](tree.lk.xz) · [Measurements](tree-set.txt) · [Single-use audit and projection](tree-cost.txt) · [Run the check](../check-tree.sh)

Run `bash cells/transfer/check-tree.sh` from the checkout root. It audits the goal, runs the standard set checker on the included proof, verifies each premise has exactly one use and counts the symbols. It needs no generation of the original shared proof. The final row below is a projection.

| Representation | Steps | Sequent symbols | Rule argument symbols |
| --- | ---: | ---: | ---: |
| Checked set tree | 1,131,291 | 118,785,957,352 | 50,967,215,408 |
| Projected strict tree | 5,404,702,403 | 11,299,192,630,470 | 5,610,202,645,400 |

The checked tree uses 289 bounded inductions and has maximum quantifier depth 238 overall and 217 in induction matrices. The 36,999,337-byte text stream shares formulas. With two bytes per symbol the set proof would occupy 339.5 GB before framing. Expanding general identities down to atoms, inserting weakenings to equalize contexts at conjunction and contracting duplicates gives an estimated 33.8 TB for the direct strict conversion. This calculation omits the optional trimming pass. It costs a particular translation. A different arrangement of cuts can change the size substantially.

The [tree converter](../../Two-ranks/tools/tree.py) ran with parameters `2 36` on the trimmed set proof, introducing 3,385 cuts. It closes the disjunction of each selected sequent universally and places the cut above the uses of the corresponding lemma. Copying all premises recursively in the original set proof would have cost 7,046,310,000,720,730 sequent symbols. A separate [measurement program](../tree_cost.cpp) adds the sizes of both premise-free identities and their recursively expanded atomic proofs using a table indexed by formula. In the strict projection it adds each weakening and contraction separately. No expanded stream of either size was generated.

## Further reduction by commuting cuts

The figures in Section 16.1 of the paper are for the direct conversion above. An optional [rewrite](../reduce.cpp) moves a cut down a single branch to remove an identity. It rechecks side conditions on the new path and keeps the replacement only when its conclusion agrees and its estimated cost falls. This removed 100,039 identities and the corresponding cuts in one pass. The rewritten set proof was checked locally. To reproduce it and check both trees, run `bash cells/transfer/check-tree.sh --reduce`. The default check and CI use the first tree.

| [After one pass](reduced-cost.txt) | Steps | Sequent symbols | Rule argument symbols |
| --- | ---: | ---: | ---: |
| Checked set tree | 931,213 | 95,475,475,778 | 39,444,209,871 |
| Projected strict tree | 834,655,024 | 1,936,196,372,559 | 924,518,387,666 |

At two bytes per symbol before framing these are 269.8 GB and 5.72 TB respectively. Both estimates expand the formulas. Only the set tree with shared syntax was replayed in this experiment.
