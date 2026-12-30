# The moving digit

**[Read the paper (PDF, 25 pages)](Moving-digit/Moving-digit.pdf)** · [LaTeX source](Moving-digit/Moving-digit.tex) · [Short offline check](#short-offline-check)

**[The moving-digit proof is complete in strict LK](transfer/moving_wphp/README.md).** Its [goal](transfer/moving_wphp/statement.goal) is byte-identical to the [published free-relation WPHP statement](../lk/certs/wphp.goal). The checker accepted 18,370,463 inferences, including 3,860 bounded inductions. The numerical parameters, the field, both assignments and the local merge are all supplied in one derivation.

Generate and verify the full proof from the repository root with

```bash
bash cells/transfer/replay.sh moving_wphp
```

The [earlier complete LK proof](../primitive/README.md) uses a different argument. The two shorter final-step derivations in the paper still give conditional statements in isolation.

## The idea

Each of the $2n$ pigeons has at least one hole below $n$. Suppose different pigeons never share a hole. Group the pigeons into blocks and count the different holes in each block, stopping at $K$. Write $a$ for that clipped count.

Why measure the square $(K-a)^2$ of the shortfall? In a merge, the change in this quantity depends on pairs of holes giving the same reading. We can bound that frequency directly. A uniform digit $d<K^2$ passes the test $(K-a)^2\le d$ with probability $1-(K-a)^2/K^2$.

A single list of digits describes the whole calculation. At round $j$, the earlier digits impose conditions on the holes and the later digits specify the source block. Digit $j$ tests the shortfall. In the next round that same digit becomes a required reading of the holes. The digit that just selected a child becomes the new test. For a worked example see the first page of [The moving digit](Moving-digit/Moving-digit.pdf).

Sections 1–3 explain the estimate. Sections 4–11 construct a short sample and justify the bounded arithmetic. Sections 12–17 distinguish the proof obligations from the checked results. Appendix A considers smaller gaps. Appendix B gives a candidate for reducing the largest induction formula in the missed-edit argument.

## Closing the field assumption

| Checked result | Role in the proof |
| --- | --- |
| [One irreducible suffices](transfer/irreducible_merge/README.md) | The quotient construction gives field operations and the addition digits. |
| [Polynomial incidence](transfer/primary_facts/README.md) | Removing a prime factor removes one translated block of marks. A supporting prime and degree determine a primary polynomial. |
| [Row counts](transfer/primary_rows/README.md) | The number of marks equals the polynomial degree. |
| [Monic bands](transfer/primary_bands/README.md) | Summing a band by columns gives its size times its degree. |
| [Column counts](transfer/primary_columns/README.md) | Monic quotients and marked multiples correspond in both directions. |
| [Adjacent bands](transfer/primary_mass/README.md) | At least $m$ primary labels belong to the band starting at $m$. |
| [Existence](transfer/primary_prime/README.md) | Without an irreducible, the labels would inject into fewer than $m$ positions. |

## Earlier stages and local proofs

Each row describes a separate checkpoint. Any remaining work listed is relative to that checkpoint.

| Part | Checked result | Remaining work |
| --- | --- | --- |
| [Short counts and ordinary PHP](Two-ranks/README.md#the-theorems) | In particular, with $n\le (1+\lfloor\log_2(X+1)\rfloor)^{12}$, any total relation from $M>n$ pigeons to $n$ holes has a collision. | This does not supply an arbitrarily large $X$ in bounded arithmetic. |
| [Short assignment](transfer/short_assignment_merge/README.md) | One bounded history realizes all the selected short edits. Only the two field conditions remain. |
| [Long assignment](transfer/long_assignment_merge/README.md) | The packed slice codes determine the long bits independently of the short choices. |
| [Signed tests and scores](transfer/query_merge/README.md) | The combined proof derives both score comparisons and both public score implications from the two bit equations. |
| [Polynomial competitors](transfer/competitor_merge/README.md) | The actual multiplier labels and evaluations supply the isolation conditions. |
| [Colouring and interpolation](transfer/palette_merge/README.md) | The hole colours and the tests of the selected columns use the same coefficient vectors. |
| [Edits and slice codes](transfer/packed_merge/README.md) | The combined proof constructs both readers' edits, fits all selected columns in one slice and proves 67 size facts. | Prove the 12 remaining hypotheses about field operations, polynomials and predictions. |
| [Reader output bits](transfer/output_merge/README.md) | The combined proof derives separation of both readers and all 56 numerical conditions. | Supply the algebraic data and prove the prediction and edit conditions. |
| [Comparison queries](transfer/comparison_merge/README.md) | The counters compute the [public tests](transfer/public_merge/README.md), [sample rows](transfer/sampled_merge/README.md) and both comparison menus. | Construct the underlying rules supplying the seed and prediction bits. |
| [The parameter choice](transfer/tuning/README.md) | All 51 numerical conditions hold for a common choice for every input. The [combined proof](transfer/tuned_merge/README.md) uses these witnesses. | Construct the field, sampling and reader interpretations and prove the remaining table properties. |
| [The local merge](transfer/scheduled_merge/README.md) | The actual earlier readings, numbered representatives and field labels give the merge inside the collision proof. | Supply the field and polynomial laws, seed, test and reader interpretations, and numerical bounds. |
| [Collision on the original relation](transfer/collision/README.md) | The WPHP matrix follows from the remaining local conditions in 2,237,956 trimmed strict steps. The projected strict tree is [2.72 TB](transfer/collision/local-paired-cost.txt). | Construct the intermediate tables and prove the merge, sampling, reader and parameter conditions. |
| [First and last cells](transfer/cell_edges/README.md) | Both endpoint estimates follow from [padding](transfer/padded_rows/README.md) and [uniqueness in a dyadic block](transfer/survivors/README.md). The fully written proofs have [4,082,116 strict steps](transfer/cell_edges/strict.txt) and [102,297 set steps](transfer/cell_edges/literal-set.txt). | The interior merge needs the field readings and representatives. |
| [Smaller inductions](transfer/applied/README.md) | The same final-digit statement with a 373,760-symbol maximum matrix and a checked one-use set tree. | Construct the local tables and prove the required bounds. |
| [Compact paths](transfer/compact_paths/README.md) | The same final-digit statement with a 438,938-symbol maximum induction matrix. | Construct the same local data from the pigeon relation. |
| [Final digit](transfer/terminal/README.md) | The endpoint count follows from the actual digit and the quotient labels of a single accepted word. | Construct the quotient labels, the other local tables and the parameter bounds. |
| [Numerical mask orders](transfer/ordered/README.md) | The [placement lemma](transfer/placement/README.md) and dyadic interval induction replace both mask matchings in a merge. | Supply the endpoint matching, the local table interpretations and the parameter bounds. |
| [Overlapping windows](transfer/windowed/README.md) | The [mask prefix](transfer/windows/README.md) gives the initial sample, empty-mask links and both cases at every step. | Supply the two mask orders in the merge, the last stage and the underlying tables. |
| [One seed array](transfer/joined/README.md) | The [common shift](transfer/row_shift/README.md) gives both comparisons with the last short list. Its fully expanded proof has 1,371,077 strict steps. | Supply the single-bit changes of test and the underlying table and field interpretations. |
| [Short list and arithmetic keys](transfer/lists/README.md) | The [paired shifts](transfer/sample_steps/README.md) give the preceding pairs and the public tests inside the combined proof. | Identify the final short list with the seed grid and prove the remaining table conditions. |
| [Long comparisons on the seed grid](transfer/seeded/README.md) | The [seed lemma](transfer/seed_action/README.md) derives the XOR mask. Its fully expanded proof has 1,972,509 strict inferences. | Connect the short list and cell tables to these grid tests and realize the reader hypotheses. |
| [Direct long comparison](transfer/direct/README.md) | Two interval inductions compare the original hits with the public scores. The auxiliary rows in field order are gone. | Construct the mask and identify the operational hits from the seed and test data. |
| [Long rows through an XOR shift](transfer/shifted/README.md) | The [interval comparison](transfer/xor_shift/README.md) removes both directed label tables. The combined contradiction has 2,118,403 trimmed strict steps. | Supply the direct rows and show how the original rows are obtained by shifting them. |
| [Combined proof with public long tests](transfer/indexed/README.md) | The [slice assignment](transfer/ledger/README.md) gives one arithmetic key for every slice. The combined contradiction has 2,116,660 trimmed strict steps. | Construct the two directed relabellings, the operational rows and the public and field tables. |
| [Combined proof in field order](transfer/unshift/README.md) | One primitive proof from the table conditions to a contradiction, including the change from the mask to the actual free row. After trimming it has 2,062,382 strict steps and 289 inductions. | Construct the data from a collision-free pigeon relation and prove the local conditions. |
| [Combined proof with menu indices](transfer/menu/README.md) | The same degree argument also controls the merge. The reader can use a separate short description of each test. | Supply the interpretation in the original pigeon relation. |
| [Public long tests](transfer/long_tests/README.md) | One common table code works for both orientations of every test. The public reader uses only the test family. | Included in the [slice assignment](transfer/ledger/README.md). |
| [Both words of a free-row test](transfer/row_pair/README.md) | For one code the arithmetic reader gives the generated word and its single-bit flip for every free input. A fully expanded strict replay took 7,831,894 inferences. | Encode the row, test and orientation with the code and connect the test results to the prediction tables. |
| [All neighbouring outputs](transfer/neighbours/README.md) | A literal strict proof gives a unique patched word and one code for all other outputs. The arithmetic lookup works for every free input. | Incorporated into the whole-word proof above. |
| [Quadratic seed design](transfer/README.md#two-positions-cover-all-intersections) | A fully written strict proof covers every intersection of two distinct rows by two positions. | The [packing proof](transfer/neighbours/README.md) uses this design. Its application to the long tests remains open. |
| [Root bounds by division](transfer/division/README.md) | Both readers use a single division condition. The derivation counts exceptional points and divides out roots in order of rank. | Verify division and the remaining labels in the actual field. |
| [Combined local contradiction](transfer/conflict/README.md) | The recovered word realizes a provably missed edit. Both table readers are in the same proof. | Construct the data from a collision-free pigeon relation and verify their local laws. |
| [Combined recovery](transfer/through/README.md) | The same chain now includes packing and unique recovery of each coefficient column. | Interpret the tables. The preceding row covers the edit step. |
| [Combined route](transfer/route/README.md) | One derivation goes from local data to a certified short target or more than $r$ certified long slices. | Construct the data and connect identifying evaluations to a missed edit. |
| [Isolation](transfer/isolate/README.md) | The agreement calculation and pointwise least-competitor argument give one isolating point. | Verify the root and agreement labels for the actual polynomials. |
| [Sampling reduction](transfer/freed/README.md) | The local data and paired seed construction force a biased short or long choice. | Realize the bit tables and exclude these witnesses by decoding. |
| [Unmasked stage induction](transfer/drift/README.md) | From local merge and final quotient witnesses it finds a single tick whose count changes too much. It needs no list of masks. | Obtain the local witnesses and prove stability for a common sample. |
| [Local merge](transfer/packing/README.md) | For $q=K^2$ the [score inequality](transfer/README.md) follows from ownership, unique readings and fresh labels. The proof derives the counts. | Construct the data from actual cells and field elements. |
| [Selecting a mask](transfer/mask/README.md) | The digit comparison and a common mask follow from local data for each word, including two injections on successful tests. | Verify the data for the actual XOR masks and cell tests. |
| [Other estimates](Two-ranks/notes/records.md) | Agreement and sample inequalities follow from finite-table laws. | Supply the tables from the actual predicates. |
| [Moving-digit reader](Moving-digit/reader/README.md) | The actual guarded decoder misses a prefix edit under its numerical hypotheses. This proof includes the moving-digit cell predicate. | Prove its intended decoding and sampling properties. |
| [Final induction](Moving-digit/README.md) | The exact parameter hypothesis implies the published unrestricted WPHP goal. | Derive the eight clauses of Section 13 for the constructed parameters. |

The paper uses the moving-digit construction. The two-rank proofs remain available for comparison. These figures measure only the final conditional proofs.

| Final induction | Largest matrix in symbols | Matrix depth | Strict LK inferences |
| --- | ---: | ---: | ---: |
| Two ranks, direct | 24,982 | 99 | 270,649 |
| Two ranks, grouped | 50,091 | 43 | 502,153 |
| Moving digit, direct | 24,991 | 101 | 270,393 |
| Moving digit, grouped | 50,686 | 45 | 507,241 |

## Short offline check

Run from the repository root on 64-bit Linux with Bash, Python 3.10 or later, xz and a C++17 compiler.

```bash
bash cells/check.sh
bash cells/transfer/check.sh
bash cells/transfer/check-tree.sh
bash cells/transfer/replay.sh applied
python3 cells/Two-ranks/tools/look.py cells/Moving-digit/moved/target.bin --consequent
```

The first command audits the statements, checks the exact published goal, runs small tests and replays the two **shared** moving-digit reader proofs. It took about 22 seconds on the development machine. It reads no large certificate files. The second checks the fully written numerical merge, quadratic seed design and four-bit lookup. The third checks the one-use set tree, audits the premise references and projects the strict expansion. The fourth regenerates and checks the combined shared strict proof from local conditions. The last prints the 75-symbol consequent. The antecedent is in [assumption.goal](Moving-digit/moved/assumption.goal). The checkers are executable implementations and have no formal correctness proof.

For both words of the free-row test, run `bash cells/transfer/neighbours/check.sh --pair`. Append `--size` to count the strict expansion or `--literal` to check it in full. Omit `--pair` for the neighbour tables alone.

## Optional literal proof kits

The [pinned data](https://github.com/coharuhi/idelta0-primes/tree/1f16d750f772e81bcbc15d1ad899aba364896219/certificates/expanded) include 33 separate streams for 19 statements and variants. Each stream writes out every formula occurrence in every inference and uses each premise once. The 33 streams are **not a proof of the parameter hypothesis**. The [format](Two-ranks/notes/Format.md) specifies the calculus.

Make a fresh directory with both kits. The script fetches the pinned data using Git, checks [the manifest](proofs.sha256), joins the split files and verifies both assembled kits. It does not start a replay. To supply an existing checkout, pass the path to its `certificates/expanded` as a second argument.

```bash
bash cells/prepare.sh ../cell-replay
```

Only the assembled directories contain the literal streams and conversion inputs. For example, with the `zstd` command installed, try a single result.

```bash
bash ../cell-replay/Two-ranks/replay.sh merge strict
```

[Moving-digit instructions](Moving-digit/README.md) · [Moving-digit stream sizes](Moving-digit/sizes.tsv) · [Earlier construction and shared tools](Two-ranks/README.md) · [Earlier stream sizes](Two-ranks/sizes.tsv)

The 29 streams in `Two-ranks` read about 146 GB after decompression. The four in `Moving-digit` read about 5.45 GB. The [large strict replay](Two-ranks/README.md#re-export-a-literal-proof) for the earlier decoder is a separate experiment, outside both kits and the short check.
