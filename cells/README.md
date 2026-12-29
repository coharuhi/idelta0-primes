# Counting holes up to a fixed cutoff

[The moving digit · 3 pages](Moving-digit/Moving-digit.pdf) · [Two ranks suffice · 21 pages](Two-ranks/Two-ranks.pdf) · [Main source](Two-ranks/paper/Two-ranks.tex) · [Addendum source](Moving-digit/Moving-digit.tex)

These drafts give a different argument for the weak pigeonhole principle with a free binary relation. The mathematical argument and its LK translation are at different stages. **The final LK inductions still have a hypothesis.** The [complete LK proof](../primitive/README.md) follows the earlier argument.

## The idea

Each of the $2n$ pigeons has at least one hole below $n$. Suppose different pigeons never share a hole. Group the pigeons into blocks and count the different holes in each block, stopping at $K$. Write $a$ for that clipped count.

Why measure the square $(K-a)^2$ of the shortfall? In a merge, the change in this quantity depends on pairs of holes giving the same reading. We can bound that frequency directly. A uniform digit $d<K^2$ passes the test $(K-a)^2\le d$ with probability $1-(K-a)^2/K^2$.

In the addendum a single list of digits describes the whole calculation. At round $j$, the earlier digits impose conditions on the holes and the later digits specify the source block. Digit $j$ tests the shortfall. In the next round that same digit becomes a required reading of the holes. The digit that just selected a child becomes the new test. For a worked example see the first page of [The moving digit](Moving-digit/Moving-digit.pdf).

Sections 1–3 of [Two ranks suffice](Two-ranks/Two-ranks.pdf) explain the estimate. Sections 4–11 construct a short sample and justify the bounded arithmetic. Sections 12–17 distinguish the proof obligations from the checked results. Appendix A considers smaller gaps. Appendix B gives a candidate for reducing the largest induction formula in the missed-edit argument.

## Current formalization

| Part | Checked result | Remaining work |
| --- | --- | --- |
| [Short counts and ordinary PHP](Two-ranks/README.md#the-theorems) | In particular, with $n\le (1+\lfloor\log_2(X+1)\rfloor)^{12}$, any total relation from $M>n$ pigeons to $n$ holes has a collision. | This does not supply an arbitrarily large $X$ in bounded arithmetic. |
| [Local estimates](Two-ranks/notes/records.md) | Merge, agreement and sample inequalities follow from explicit finite-table laws. | Supply the tables from the actual predicates. |
| [Moving-digit reader](Moving-digit/reader/README.md) | The actual guarded decoder misses a prefix edit under its numerical hypotheses. This proof includes the moving-digit cell predicate. | Prove its intended decoding and sampling properties. |
| [Final induction](Moving-digit/README.md) | The exact parameter hypothesis implies the published unrestricted WPHP goal. | Derive the eight clauses of Section 13 for the constructed parameters. |

The two direct versions illustrate why inference count and formula size should be reported together. The number of mathematical rounds is smaller in the moving-digit version. These figures measure only the final conditional proofs.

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
python3 cells/Two-ranks/tools/look.py cells/Moving-digit/moved/target.bin --consequent
```

The first command audits the statements, checks the exact published goal, runs small tests and replays the two **shared** moving-digit reader proofs. It took about 22 seconds on the development machine. It reads no large certificate files. The second prints the 75-symbol consequent. The antecedent is in [assumption.goal](Moving-digit/moved/assumption.goal). The checkers are executable implementations and have no formal correctness proof.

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

[Two-ranks instructions](Two-ranks/README.md) · [Moving-digit instructions](Moving-digit/README.md) · [Main stream sizes](Two-ranks/sizes.tsv) · [Addendum stream sizes](Moving-digit/sizes.tsv)

The full sets of 29 and 4 streams read about 146 GB and 5.45 GB after decompression. The much larger optional strict conversion described in Section 17 of the paper is a separate experiment on the two-rank decoder. It is not part of either kit or the short check.
