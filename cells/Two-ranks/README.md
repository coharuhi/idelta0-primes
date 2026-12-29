# Two ranks suffice

[Research draft (PDF)](Two-ranks.pdf) and literal replay kit, 29 December 2026. See also [The moving digit](../Moving-digit/README.md) for a shorter description of each round.

**The new argument is a mathematical proof draft. The last six derivations in this kit are conditional.** They establish an implication from the parameter statement in Section 13 to doubling for a free binary relation. Proving that statement for the constructed tests in primitive LK is still open work. None of the auxiliary results should be added up and described as the size of a complete proof.

The input assumption says each of the $2n$ pigeons has at least one of the $n$ holes. A collision uses distinct pigeons and a common hole. There is no assumption of functionality. The only induction in the checker is first-order bounded induction with $R$ allowed.

## Where to start

Read [the paper source](paper/Two-ranks.tex), especially Sections 1–3. The compiled paper accompanies the kit. The starting question is what happens to $q$ blocks of $K$ pigeons when they are joined and just one of $q$ possible readings of a hole digit is retained. The test only has to count up to $K$. Two ranks make the loss proportional to the squared shortfall. A single list of experiments then suffices for all levels. The list construction is the more substantial part of the proof.

For an actual unconditional pigeonhole calculation, try `php`. For the new final induction, compare `square` with `pair`. To inspect the exact consequent without calling a generator, run

```bash
python3 tools/look.py proofs/pair/target.bin --consequent
python3 tools/look.py proofs/pair/target.bin --consequent --prefix
```

The first command expands the notation into familiar connectives and the second prints the 75 primitive symbols. Omit `--consequent` to see the beginning of the whole conditional statement. Add `--limit 0` to print the entire formula. The decoded text is only a reading aid. The binary goal is checked in full.

## Replay

[Assemble the kits](../README.md#optional-literal-proof-kits) first and change to the assembled `Two-ranks` directory. The statement audit alone also works directly from the repository.

Run the following inside this directory on little-endian 64-bit Linux. Use Bash, Python 3.10 or later, a C++17 compiler and the `zstd` command line tool. Python needs only its standard library for normal replay. The Bash scripts raise the stack limit to 256 MiB. Allow several GiB of memory for the largest case. Replay needs no network and no upstream repository. The scripts use a temporary build directory and never store a decompressed proof.

```bash
sha256sum --strict -c SHA256SUMS
bash replay.sh audit
bash replay.sh quick
bash replay.sh php strict
bash replay.sh pair both
bash replay.sh all
```

The default is `quick`. It replays both formats of `merge`, `agree`, `bridge` and `square`. The second argument can be `set`, `strict` or `both`. `all` checks 29 supplied streams covering 17 statements, including some variants of the same mathematical argument. A case without a distributed strict stream is marked as such. A request consisting entirely of absent streams fails. Check the exit status and the final number of successful replays.

Running all checks reads exactly 145,981,849,510 decompressed bytes, including framing. See `sizes.tsv` for the individual lengths. A clean run here using `DIRECT_ZSTD=1` took 8 minutes 4 seconds. It included compilation and the audits. This is a measurement on one machine. A machine with expensive pipe transfers may benefit from the optional Linux in-process Zstandard adapter. It requires the development headers and library for libzstd. With the adapter use

```bash
DIRECT_ZSTD=1 bash replay.sh all
```

The stack checker is [literal/flatcheck.cpp](literal/flatcheck.cpp). The optional adapter only changes how the uncompressed bytes reach it. [The independent implementation guide](notes/Format.md) defines the byte format, rules and arithmetic axioms. The checker has tests for bad bounds, capture, missing premises, malformed records and other errors. It has not been formally verified. All the programs in this package come from the same research effort.

## The theorems

| ID | Meaning |
|---|---|
| `prefix` | An unconditional prefix counter for one section of an arbitrary binary relation, up to $(1+\lfloor\log_2(x+1)\rfloor)^{12}$. |
| `rectangle` | Exact counts across a rectangle with both sides at most $k^{12}$, for $k=\lfloor\log_2 X\rfloor\ge2^{256}$. |
| `php` | For every $X$, if $n\le (1+\lfloor\log_2(X+1)\rfloor)^{12}$, arbitrary $M>n$ pigeons with a total relation into $n$ holes give a collision. There is no hypothesis on $M$ beyond $M>n$. |
| `transpose` | Equality of the two orders of counting on the same short rectangle. |
| `select` | Given a row inequality on two indicator arrays, one column satisfies the corresponding inequality with the correct scaling by length. |
| `merge` | The two-rank merge estimate given three tables obeying explicit increment laws. |
| `agree` | The identifying-point inequality given four counting tables. |
| `sampling` | A comparison with equal lengths for sample and free row, including a further average over masks. |
| `bridge` | The one-bit comparison for possibly unequal lengths at a single chosen mask. |
| `reader` | The partial, single-valued reader must miss some prefix edit at the indicated dyadic sizes. |
| `decoded` | The preceding theorem with the actual long decoder including the cell predicate. Functionality of the guarded graph is discharged within the proof. |
| `route`, `bundle` | Conditional final induction on $p^3$ entries with even tape counts, then a grouped version. |
| `light`, `shallow` | Conditional final induction on $p^3$ entries using odd tape counts, then a grouped version. |
| `square`, `pair` | Conditional final induction on $p^2$ entries with a single short polynomial and two nine-level games, then a grouped version. |

The `php` result is a genuine theorem in the weak system. Turning it into the unrestricted goal by choosing a sufficiently large $X$ would require a growth principle. Section 12 of the paper instead exploits clipped counts and a short list.

### What the sizes mean

[counts.tsv](counts.tsv) gives the measured step count, bounded inductions, full sequent tokens, full rule argument tokens and compressed storage bytes of each supplied stream. Proof sharing, formula sharing and rule abbreviations are absent from these streams. The two token counts do not include framing. For instance `square` in strict LK uses 270,649 steps, 490,640,466 sequent tokens and 238,324,898 rule argument tokens. Its sequent count alone is a poor measure of the work.

[trees.tsv](trees.tsv) describes the one-use set trees immediately before export. The `tree.txt` files give the full term and formula measures. The `tree-R.txt` files use the same structure with only $R$ occurrences charged. The local `padded-set.txt` and `padded-strict.txt` are measurements from an earlier, shared stage. Their extrapolations of naive tree expansion are not the distributed streams. The conversion in `tools/tree.py` introduces cuts on universal closures before literal export. The `decoded` set version also removes redundant identities. In this case the input tree has 52,823 steps and the literal stream has 41,409. Strict outputs can use further rearrangements before expanding identities and structural steps.

For `pair` the largest induction matrix has 50,091 tokens at quantifier depth 43. The smaller `square` matrix has 24,982 tokens at depth 99. These figures measure just those proofs. Neither number bounds the required matrices in missing derivations. The more expensive `decoded` proof already has a formula of 52,076,741 tokens.

## What is checked about the statements

Each theorem has a `statement.goal` presentation and an independently expanded `target.bin`. For the six outer implications the full remaining parameter statement is also supplied as `assumption.goal`. The original 28-line text for the consequent is `proofs/wphp.goal`.

* `tools/audit_binary.py` independently expands each text statement and compares the binary target.
* `lk/audit_log.py` and the prefix, rectangle, PHP, transpose and selection audits check the recurrence and common graph of the logarithm and the form of the counting statements. The short counter comparison extracts a bounded graph and checks all of its uses. The prefix laws are part of what is proved.
* `tools/audit_records.py` reconstructs the complete finite-table statements. [The tables](notes/records.md) spell out the hypotheses. Supplying the tables for the intended mathematical objects is a further obligation.
* `tools/audit_reader.py` checks the generic and specialized missed-edit conclusions. The inner bounded predicates in the latter are still to be justified as decoding the intended field data.
* `tools/audit_outer.py` checks the eight clauses, the common bounded score graph with one positive occurrence of $R$, and the exact unrestricted free-relation consequent. It treats the score graph as a syntactic formula. It does not show that the parameters exist or that the score means the intended count.

The files `proofs/weights.goal`, `count.goal`, `log_total_full.goal` and `log_rules_full.goal` provide comparison formulas for the audits. The literal checker reads only the goal and proof for the chosen theorem. There are no imported theorem files in its proof language. The two experiments called by `audit` check small instances and arithmetic bounds. No finite experiment is used as an axiom.

## A more compact possible proof of the missed edit

Appendix B and [the implementation note](notes/path.md) describe a further change to the proof of `decoded`. Write the computation record backwards. Then an extra transition is added at the end, preserving the existing prefix. One universally selected request suffices for the three reads at a step. After completing a partial reader by taking the bitwise union of its possible raw answers, two path tests in an antecedent can share a single formula in the same way.

The candidate diagonal matrix has 32,693 symbols at depth 104, or 91,292 symbols at depth 43. The new induction axioms have been checked for admissibility. The new base and successor proofs remain mathematical arguments. Neither of the changes is counted as a replacement for the existing verified derivation. To measure and check the new syntax separately, run

```bash
g++ -std=c++17 -O3 -DSTRICT_LK literal/flatcheck.cpp -o ../path-check
python3 -B experiments/path.py --checker ../path-check --test
```

## How the counter stays small

At one layer a request of length $Q$ starting at $S$ asks for the weight $v$ through a fixed cutoff. If $Q>1$, choose $q$ such that $Q=hq$ and supply a tape of $h+1$ prefix sums. Challenge any address $a\le S+Q$. Supply a proposed weight $u$ for the lower request at that address. For every $j<h$ with $a=S+jq$, verify that the consecutive tape entries differ by $u$, and that the endpoints are zero and $v$. The four required digits can be checked by one test on a universally supplied position and value. The lower request occurs once. For trivial lengths pass the original start and value down with length zero. This uses four nested quantifiers on the path through one layer. The growth lemma supplies existence even at addresses without a matching $j$.

The implementation in `lk/slim/context.py` uses 16 layers. The weight graph is positive in its single input occurrence. An exact indicator uses two occurrences of the original relation. Changing to lower bounds permits a single positive occurrence throughout the final score. See [the numerical dictionary](notes/Encoding.md), [threshold games](notes/game.md), [the selector](notes/one.md) and [the spaced polynomial calculation](notes/spread.md).

## Re-export a literal proof

The generating inputs `tree.lk` and `tree.trace` are redundant for direct replay. They allow re-export without an upstream checkout. Use a fresh destination outside the kit.

```bash
bash export.sh bridge strict ../new-bridge
bash export.sh square set ../new-square
```

Each export compares the generated target to the external target and checks the new proof. Compressed bytes can vary between versions of Zstandard. When a matching stream is distributed, the numerical counts must agree. Use care with optional strict conversions of large set-only cases. The `decoded` strict conversion alone writes 850,713,688,132 bytes through the compressor. This extra stream is omitted from the package. The set version with the identical binary target is included. A separate experiment generated the strict stream, compared its goal to the set goal and checked it with the strict checker. That run added progress reporting and allowed the decompression adapter to wait while the compressed file was being written. It passed in 43 minutes 6 seconds of checker wall time with 175,436,510 inferences, 14 inductions, 286,744,457,345 sequent tokens and 136,858,624,863 argument tokens. The compressed file was 2,963,904,273 bytes. This is a separate experiment and is excluded from all 29-stream totals.

For that experiment the command `DIRECT_ZSTD=1 bash export.sh decoded strict ../strict-decoder` uses the optional Python `zstandard` module and the Linux adapter.

## Rebuild from the arithmetic project

This is optional. The generators assume [the upstream source revision](https://github.com/coharuhi/idelta0-primes/tree/81a68f80addc7173d927fd2e983dd30aa730120b) with the matching generator inputs. Have Bash, GNU core utilities, Python, a C++17 compiler, GMP including the C++ library, xz, tar and Zstandard available. The [upstream instructions](https://github.com/coharuhi/idelta0-primes/blob/81a68f80addc7173d927fd2e983dd30aa730120b/primitive/README.md#rebuilding-the-proof) explain how to fetch and verify the input archive. In a working directory containing this kit as `Two-ranks` the following uses separate new directories.

```bash
git clone --no-checkout https://github.com/coharuhi/idelta0-primes.git upstream
git -C upstream checkout --detach 81a68f80addc7173d927fd2e983dd30aa730120b
git init wphp-data
git -C wphp-data fetch --depth=1 https://github.com/coharuhi/idelta0-primes.git 61ab6cd3d134a3b0d38594c6ab55f4cc23259be7
git -C wphp-data checkout --detach FETCH_HEAD
manifest="$PWD/upstream/primitive/extras.sha256"
(cd wphp-data/certificates/extras && sha256sum --strict -c "$manifest")
tar -C upstream --keep-old-files -xJf wphp-data/certificates/extras/inputs.tar.xz
bash Two-ranks/rebuild.sh upstream rebuilt
```

Only the private build copy receives the counter generator changes. The script runs both shared proof checkers on the arithmetic derivations, converts them to one-use set trees and compares goals to the kit. For the supplied revision a fresh build reproduced all 17 goals, traces and one-use trees byte for byte. This regeneration is a check on the process. The direct streams remain independently replayable without trusting any generator.
