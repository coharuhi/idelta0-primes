# Local steps in the moving-digit argument

[The paper](../Moving-digit/Moving-digit.pdf) · [Proof status](../README.md) · [Literal LK rules](../Two-ranks/notes/Format.md)

**[Complete proof of WPHP](moving_wphp/README.md)** gives the original free-relation conclusion with no auxiliary hypotheses. Run `bash cells/transfer/replay.sh moving_wphp` from the repository root. The strict replay checks 18,370,463 ordinary LK inferences, including 3,860 bounded inductions.

**[Existence of the irreducible](primary_prime/README.md)** follows from [primary uniqueness](primary_facts/README.md), [row counts](primary_rows/README.md), [band totals](primary_bands/README.md), [exact column counts](primary_columns/README.md) and [the lower bound for top labels](primary_mass/README.md). Run `bash cells/transfer/replay.sh primary_prime` to check this part alone.

## Intermediate proofs

**[One remaining hypothesis](irreducible_merge/README.md)** uses the [quotient field](residue_field/README.md) and its [binary representation](binary_field/README.md) to reduce both field conditions to existence of one irreducible. Run `bash cells/transfer/replay.sh irreducible_merge`.

**[The collision proof under just the field conditions](short_assignment_merge/README.md)** constructs the [long bits](long_assignment_merge/README.md) first, then uses a [history](history/README.md) and its [signals](history_signal/README.md) to choose all short bits in order. Run `bash cells/transfer/replay.sh short_assignment_merge` for the combined proof. The two outstanding conditions are the field laws and binary addition.

**[The signed tests in the collision proof](query_merge/README.md)** uses the [canonical references](word_merge/README.md), [competitor counts](competitor_merge/README.md), [hole colours](palette_merge/README.md) and [column interpolation](interpolation_merge/README.md). Run `bash cells/transfer/replay.sh query_merge` to check the combined proof. Four hypotheses remain, covering field arithmetic and the two bit assignments.

**[A code for each evaluated slice](packed_merge/README.md)** uses [field-width columns](width_merge/README.md), [canonical edit codes](canonical_edit/README.md) and [rectangular bit packing](field_blocks/README.md). The collision statement has 12 remaining hypotheses. Run `bash cells/transfer/replay.sh packed_merge`.

**[Selected edits in the collision proof](stage_merge/README.md)** uses the [long columns](column_merge/README.md), the [unique stage of each short address](edit_address/README.md) and [codes for the selected edit](edit_realize/README.md). Run `bash cells/transfer/replay.sh stage_merge` for the combined conditional proof.

**[Room for the requested words](edit_capacity/README.md)** uses the [slot test](edit_places/README.md) and [dyadic coding](edit_code/README.md) to fit a short row or a single long column into a positive candidate. Run `bash cells/transfer/replay.sh edit_capacity`.

**[Reader outputs by bit position](output_merge/README.md)** uses the [arithmetic comparison rows](comparison_merge/README.md), [sample addresses](sampled_merge/README.md) and [public tests](public_merge/README.md). All 56 numerical facts are proved. The remaining conditions concern the algebra, predictions and compatible edits. Run `bash cells/transfer/replay.sh output_merge` for the combined conditional proof.

**[The collision proof with constructed parameters](tuned_merge/README.md)** uses the [simultaneous numerical choice](tuning/README.md). Run `bash cells/transfer/replay.sh tuned_merge` for the combined conditional proof or `bash cells/transfer/replay.sh tuning` for the unconditional numerical theorem.

**[A merge with no local merge premise](scheduled_merge/README.md)** uses the [scheduled survivors](schedule/README.md) and both [window transitions](changes/README.md). Run `bash cells/transfer/replay.sh scheduled_merge`.

**[The projected reading in the combined proof](projected_merge/README.md)** uses the [explicit fresh labels](product_labels/README.md) to discharge the regular coincidence assumption. Run `bash cells/transfer/replay.sh projected_merge`.

**[Coincidences of two survivors](fibers/README.md)** uses the [explicit reading](shear/README.md) and [high-bit product labels](products/README.md) to isolate the exceptional field points. Run `bash cells/transfer/replay.sh fibers`.

**[A constructed incidence table](numbered_merge/README.md)** uses the [numbered entries](register/README.md), [fixed parent](located/README.md) and [cell transport](stable_cell/README.md) in the conditional collision proof. Run `bash cells/transfer/replay.sh numbered_merge`.

**[Numbering the representatives](enumeration/README.md)** uses the [disjoint child blocks](branches/README.md) and a bounded prefix count to enumerate exactly the occupied positions. Run `bash cells/transfer/replay.sh enumeration`.

**[One parent for the whole window](located/README.md)** constructs the widths and the unique parent and identifies all child indices. Run `bash cells/transfer/replay.sh located`.

**[The merge from matches of representatives](matched_merge/README.md)** uses the [two mask digits](mask_digit/README.md) and the two row lemmas to derive both numerical comparisons and the child cap. Run `bash cells/transfer/replay.sh matched_merge` for the combined conditional proof.

**[Child](child_row/README.md) and [parent](parent_row/README.md) comparisons** derive the two directions of the digit test from matching canonical representatives and preserving distinct surviving holes. Run `bash cells/transfer/replay.sh child_row` or `bash cells/transfer/replay.sh parent_row`.

**[Direct numerical tests in the merge](counted_merge/README.md)** uses the [two incidence counts](count_tests/README.md) to discharge the links to the auxiliary binary rows. Run `bash cells/transfer/replay.sh counted_merge`.

**[Occupied colors in the collision proof](ranked_cells/README.md)** uses the [padded-cell representatives](occupied_cells/README.md) at every stage. Run `bash cells/transfer/replay.sh ranked_cells` for the combined conditional proof.

**[Representatives and the converse bound](representatives/README.md)** constructs the count of occupied colors and proves that any bounded selection of distinct members fits under the cutoff count, assuming the stated algebraic conditions. Run `bash cells/transfer/replay.sh representatives`.

**[A point avoiding all exceptional pairs](avoid/README.md)** uses the root bound and two bounded inductions over unions to find one point working for all the pairs. Run `bash cells/transfer/replay.sh avoid`.

**[Representatives of a padded cell](cell_slots/README.md)** uses [two bounded minima](slots/README.md) to choose distinct members and proves the digit test for the maximum attainable length. Run `bash cells/transfer/replay.sh cell_slots`.

**[A collision from local table properties](collision/README.md)** uses the padded input at every stage and derives the WPHP matrix with the original free relation. The [local cuts](collision/README.md#leaving-hypotheses-in-context) reduce the projected strict tree from 3.94 to 2.72 TB. Run `bash cells/transfer/replay.sh collision` for that conditional proof.

**[The first and last cells](cell_edges/README.md)** includes [literal strict](cell_edges/strict.txt) and [set](cell_edges/literal-set.txt) replays. Run `bash cells/transfer/cell_edges/literal.sh` to stream all 4,082,116 strict steps or `bash cells/transfer/replay.sh cell_edges` for the shared proof. The two shorter lemmas have fully expanded strict replays. Use `bash cells/transfer/padded_rows/literal.sh` for [padding](padded_rows/README.md) and `bash cells/transfer/survivors/literal.sh` for [uniqueness in each dyadic block](survivors/README.md).

**[Placing a full mask](placement/README.md)** uses the [two position maps](layout/README.md) to choose one XOR shift for every mask on a fixed word. Run `bash cells/transfer/placement/literal.sh` for the fully expanded proof.

**[Smaller inductions](applied/README.md)** uses one occurrence of the witness condition in each minimum argument and combines the two reads for products and agreements. Run `bash cells/transfer/replay.sh applied`.

**[Compact paths](compact_paths/README.md)** proves the same statement with smaller induction formulas. Run `bash cells/transfer/replay.sh compact_paths` for the combined proof or `bash cells/transfer/requests_lk/literal.sh` for the [literal reader proof](requests_lk/README.md).

**[The final digit](terminal/README.md)** uses the [actual digit](last_digit/README.md) and a [numerical interval](tail_shift/README.md) to remove the endpoint mask matching. Run `bash cells/transfer/replay.sh terminal`.

**[The two mask orders](ordered/README.md)** uses the window of the generated word to derive both count comparisons in a merge. Run `bash cells/transfer/replay.sh ordered`.

**[Overlapping windows](windowed/README.md)** uses the [prefix lemma](windows/README.md) to prove all directed steps, including the unchanged case. Run `bash cells/transfer/replay.sh windowed`.

**[One seed array for both branches](joined/README.md)** uses the [common row shift](row_shift/README.md) to prove both comparisons with the short list. Run `bash cells/transfer/replay.sh joined` or `bash cells/transfer/row_shift/literal.sh` for the fully expanded row-shift lemma.

**[The short list in the combined proof](lists/README.md)** uses the [two previous pairs](sample_steps/README.md), arithmetic keys and a common room bound. Run `bash cells/transfer/replay.sh lists`.

**[Long comparisons on the seed grid](seeded/README.md)** uses the [seed action](seed_action/README.md) to obtain the XOR mask. Run `bash cells/transfer/replay.sh seeded` or `bash cells/transfer/seed_action/literal.sh` for the fully expanded seed lemma alone.

**[Direct long comparison](direct/README.md)** uses two interval inductions to remove the auxiliary rows in field order. Run `bash cells/transfer/replay.sh direct`.

**[Long comparisons through an XOR shift](shifted/README.md)** uses the [dyadic interval proof](xor_shift/README.md) to remove both long label tables. Run `bash cells/transfer/replay.sh shifted`.

**[Combined proof with public long tests](indexed/README.md)** uses the [slice assignment](ledger/README.md) and an explicit numerical key range. Run `bash cells/transfer/replay.sh indexed`.

**[Combined proof in field order](unshift/README.md)** uses two directed injections per seed to pass from the XOR mask to the actual free row. Run `bash cells/transfer/replay.sh unshift` for the whole local contradiction.

**[Combined proof with separate menu indices](menu/README.md)** uses division in the merge, isolation and recovery. Each comparison can refer to an independently indexed test. Run `bash cells/transfer/replay.sh menu` to check the full local contradiction.

**[Divide out one root](division/README.md)** derives the degree estimates for both readers from the zero-degree and division conditions, and includes the resulting contradiction. Run `bash cells/transfer/replay.sh division`.

**[From the local conditions to a contradiction](conflict/README.md)** uses the recovered words to contradict the first missed edit. The proof includes both readers. Run `bash cells/transfer/replay.sh conflict`.

**[Combined proof through column recovery](through/README.md)** determines every long column separately or one short polynomial. Run `bash cells/transfer/replay.sh through`.

**[Packing the identifying evaluations](selector/README.md)** uses the arithmetic tape and a proof that every requested rank occurs. Run `bash cells/transfer/replay.sh selector`.

**[Combined proof through the identifying evaluations](route/README.md)** includes the steps from merge to isolation in one derivation. Run `bash cells/transfer/replay.sh route`. The hypotheses and remaining work are set out on that page.

**[Isolating a good polynomial](isolate/README.md)** uses the actual correctness bits, agreement labels and a bounded search at each evaluation point. It gives the combinatorial isolation step used in both choice arguments. Run `bash cells/transfer/replay.sh isolate`.

**[From merge witnesses to a biased choice](freed/README.md)** uses the paired seed comparisons and the two free-row sums to force a violation of one of the choice bounds. It includes the unmasked derivation. Run `bash cells/transfer/replay.sh freed`.

**[A large change on one tick](drift/README.md)** uses the unmasked counts for the stage induction. It includes the merge and endpoint derivations and forces a violation of stability from local witnesses. Run `bash cells/transfer/replay.sh drift`.

**[One mask for all sample words](mask/README.md)** connects the threshold test to this calculation and selects a common column. It includes the merge derivation. Run `bash cells/transfer/replay.sh mask`.

**[Merge from incidence and fresh labels](packing/README.md)** proves the score estimate without assuming any counting tables. Run `bash cells/transfer/replay.sh packing` for the shared strict proof. The smaller calculation below uses explicit table hypotheses and has a fully expanded proof.

## Public long tests

[One index for an oriented test](long_tests/README.md) packs the row, the test and its orientation with the neighbouring tables. It proves both key bounds and the pointwise prediction condition for every input. Run `bash cells/transfer/replay.sh long_tests`.

## Both words in the free-row test

[The whole-word theorem](row_pair/README.md) constructs the word for every candidate code. One code gives exactly the generated word and its flip as the free input varies. Run `bash cells/transfer/neighbours/check.sh --pair` for the shared strict proof. Add `--size` to count the literal strict expansion or `--literal` to check it in full.

## One code for all other outputs

[The joint lookup theorem](neighbours/README.md) constructs each patched row as a unique integer and packs the truth tables into one number. The reader uses arithmetic alone. Run `bash cells/transfer/neighbours/check.sh` for the shared strict proof or add `--literal` to stream all 4,979,942 strict inferences with no sharing.

## Four bits for each other output

[The lookup theorem](lookup/README.md) applies the two-position covering argument inside a fully written proof. The result gives one number below 16 and verifies the answer for every decoding of it. Run `bash cells/transfer/check.sh` for all three literal trees.

## Two positions cover all intersections

[Exact goal](design/statement.goal) · [Proof](design.py) · [Literal strict replay](design/strict.txt)

For positive $d,w$ every index below $d^3$ has three digits $a,b,c<d$. The row uses the seed coordinates $(t,a+bt+ct^2)$ for $t<w$. The second coordinate is below $dw^2$. Distinct row indices admit two positions $s_0,s_1<w$ covering every shared coordinate. The proof allows repeated positions if the rows meet at most once.

Equality at $x,y$ with $x\ne y$ gives equality of $b+c(x+y)$ for the two rows. Three different points would give equal leading coefficients and then equal rows. This arithmetic argument has no field or root assumptions. The fully written strict proof has 14,860 inferences, two bounded inductions, 1,162,441 sequent symbols and 526,948 rule-argument symbols. It is checked alongside the numerical merge below. The [joint proof](neighbours/README.md) uses the covering positions to construct the tables.

## The merge at the new radix

[Exact goal](merge/statement.goal) · [Generator](merge.py) · [Statement audit](audit.py) · [Strict replay report](merge/strict.txt)

Sections 2, 15 and 17 explain why the earlier arithmetic certificate needed changing. The new result discharges the numerical part for the radix of this paper. It has a fully written strict LK proof with 19,427 inferences, three bounded inductions, 2,540,930 sequent symbols and 993,842 argument symbols.

Let $0<K\le H$. Set $q=K^2$, $p=H^4$, $P=p^2$ and $\rho(x)=2Kx-x^2$. The conclusion is

$$
 PV \le W + 2PqK .
$$

Here $V$ is the total score over the children and $W$ the total score over the $P$ field pairs and $q$ readings of a parent. Dividing by $PqK^2$ gives the loss $2/K$. The first two [table laws](../Two-ranks/notes/records.md#the-merge) use the same address encoding as before. In the third law an off-diagonal agreement count $x$ must satisfy $qx\le P+qHp$. A diagonal entry contributes zero in the intended application. There are no ceiling parameters, division symbols or assumptions about rounding.

The second moment uses the sum $M$ of the child counts and the total $E$ in the third table. The first table gives $M\le qK$. The third gives

$$
 qE\le(P+qHp)M^2\le PM^2+Pq^2K,
$$

since $qHpK=pHK^3\le pH^4=P$. Combining this with $qV+M^2\le 2qKM$ and $2KPM\le W+PM+E$ gives the stated result by cancellation of $q$.

The universal variables in the goal are $H,K,B,M,V,W,E$ (indices 310, 311, 315–319). The free predicate encodes records using radix $B$. The statement is conditional on the three predecessor laws, base cases and terminal records. Constructing those tables from the cells and field evaluations is a separate obligation. In particular this proof does not establish the entire parameter hypothesis of Section 13.

## Replay

From the repository root run

```bash
bash cells/transfer/check.sh
```

This uses Bash, xz, Python 3.10 or later and a C++17 compiler on little-endian 64-bit Linux. The audit reconstructs the formula including all bounds and antecedents, compares the text and binary goals, and imports no proof writer. The strict checker reads only the goal and the decompressed proof. It checks each rule with all formula occurrences written out.

For a separate regeneration of the shared derivation run `bash cells/transfer/regenerate.sh ../transfer-build` with a fresh destination. Setting `ORBIT_TOOLS` to the absolute path of an existing `rebuilt/prefix/tools` from the [upstream rebuild](../Two-ranks/README.md#rebuild-from-the-arithmetic-project) also regenerates and compares the fully expanded bytes.
