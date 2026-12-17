# Reading the primitive LK expansion

The [extraction report (PDF)](../proof-extraction.pdf) has a diagram of the main lemmas, a statement of the summation schemas and a comparison of both wide depths. Its last four pages discuss induction complexity and how to reproduce the measurements.

The [primes proof](STATEMENTS.md) includes its WPHP instance in arithmetic. Neither WPHP nor a summation principle is an axiom. There is a practical way to check the proof with sharing, and a way to inspect the individual LK instructions it describes.

**The complete line-by-line check is still out of reach.** The main files contain abbreviations. The original depth-42 graph has 4,398,046,511,104 successive layers on one path. The [shorter proof](#a-shorter-summation-range) reduces this to 549,755,813,888. The compact replay checks blocks with formal inputs and verifies their connections. Running the literal checker on one short arithmetic summation already takes over a billion inferences.

## Reproduce the checks

Run from `lk/` on Linux with Python 3.12 and a C++17 compiler. The first command regenerates the main proofs and templates. Skip it if already done. Choose a new directory under `certs/` for each program.

```sh
python3 prove.py --emit --jobs 2
python3 -m repeated.compile_sections certs/program
python3 -m repeated.verify certs/program
python3 test_repeated.py
```

The program consists of `steps.txt` and `ports.json`, together 1,409,349 bytes. Keep the appropriate main file, `wphp.lk` (822,011,995 bytes) or `unbounded.lk` (843,117,589 bytes), and its original goal. These are all the proof data used by the new replay. No Lean installation, precompiled theorem, external pattern file or template proof is needed once the program has been built.

The [driver](repeated/verify.py) checks the paired logical fragments, the [primitive program](repeated/register_check.py) and its two universally quantified conclusions. The [linker](repeated/link.cpp) receives each conclusion together with a proposed formula for use in the main proof. Run the driver, since supplying conclusions to the linker by hand would bypass the first part of the check.

At each call the linker substitutes the bounded weight into the proved conclusion and opens its six universal quantifiers with the actual arguments. It derives a sequent matching the resulting formula to the proposal, descending to equal subformulas where it uses the paired identity block. It then checks six existential introductions on the negative side and cuts against the universally quantified theorem. Only the resulting singleton is available to the main proof. For each of the two files this takes 757,917 explicit inferences, including 18,714 introductions of the numerical arguments and 3,119 cuts. There are 115,403 uses of paired identity in these matches. The [body reader](prime_verify.cpp) checks the final singleton against the independently specified sentence. For primes it also checks the conjunction and the quantitative bound.

This compressed check trusts the handling of formal registers, repeated blocks, substitution and abbreviations, in addition to the primitive calculus. It does not certify the source code of the writers, prove the indexing algorithm correct, or replay every line of the enormous expansion. The [Lean metaproof](admissibility.md#5-what-lean-verifies) is independent.

## Actual arithmetic sums, line by line

The first `sum` in the primes proof uses an arithmetic weight. Its first four arguments are distinct variables. The length is a term and the weight cap is 1. The following commands use that weight and those arguments, uniformly rename variables, and close the free parameters by universal quantifiers. This is the **original depth 17**. The conclusion is the conditional summation theorem for that input. Proving its hypotheses and using its conclusion are separate steps in the main proof.

```sh
set -o pipefail
c++ -O3 -std=c++17 repeated/mk.cpp -o certs/write-steps
c++ -O3 -std=c++17 repeated/kernel.cpp -o certs/check-steps
python3 -m repeated.compile_sections certs/first --arithmetic certs/unbounded.lk
python3 -m repeated.check_instance certs/unbounded.lk certs/first/weight.goal
certs/write-steps certs/first/steps.txt 17 |
  certs/check-steps 17 certs/first/weight.goal
```

The [input comparison](repeated/check_instance.py) reads the two files independently of the compiler and checks the renaming, the arithmetic weight and the numerical arguments. The [writer](repeated/mk.cpp) emits the individual instructions through the pipe. The separate [checker](repeated/kernel.cpp) accepts the primitive logical and structural rules, atomic identity and equality substitution, reflexivity, the 17 arithmetic leaves and bounded induction from [FORMAT.md](FORMAT.md). It reconstructs the target from the depth and weight data. Arithmetic mode rejects every declaration of the oracle. There are no instructions for intervals, sums or previously verified theorems in this stream.

The weight input records the two numerical arguments as the sides of an equality to keep them in the same syntax table as the weight. The checker unpacks the two terms. That equality is never an assumption or a theorem. Use `--mode weight` at compilation to leave length and cap universally quantified. For the generic binary weight, use `certs/program/steps.txt` and omit the weight file from the checker command.

| Depth-17 derivation | Primitive inferences | Bounded inductions | Syntax declarations |
| --- | ---: | ---: | ---: |
| Binary weight | 1,738,305,812 | 524,294 | 387,983,876 |
| Arithmetic weight with general length and cap | 1,738,314,363 | 524,294 | 387,987,605 |
| Arithmetic call 1 with actual length and cap | 1,738,314,709 | 524,294 | 387,987,709 |
| Arithmetic call 168 with actual length and cap | 1,738,310,852 | 524,294 | 387,985,667 |

The run with the actual arguments of the first call took about 46 minutes and 1,684 MiB peak checker memory in one Linux run. Call 168 took about 49 minutes with the same peak memory. To reproduce it, add `--index 168` to both the compilation and the input comparison commands and use a new directory in place of `certs/first`. The pipe avoids storing the stream.

These are standalone derivations. Their construction shares the arithmetic part of the proof and prunes unused branch outputs. The numbering below uses a different convention for inserting a general derivation into the main proof.

### Reading the plain text

The pipe encodes each opcode and its operands as 32-bit integers. At a checkpoint, two lists give the previously checked sequents and previously declared expressions to retain, in order. An omitted reference cannot subsequently be used. The [text renderer](repeated/plain.py) undoes the syntax renumbering and emits ordinary `keep` lines for the proof table. The following small example has the same statement as the direct template writer, so the two outputs can be compared with the original [check.py](check.py).

```sh
python3 flat.py certs/reference.lk --depth 2
python3 flat_target.py certs/reference.goal --depth 2
certs/write-steps certs/program/steps.txt 2 |
  python3 -m repeated.plain > certs/literal.lk
python3 check.py certs/reference.goal certs/literal.lk
```

This checks 81,996 primitive inferences, including 22 bounded inductions. The [test suite](test_repeated.py) also checks absolute-address text, compares the indexed and sequential instructions with all their formula operands, replays a nested arithmetic example, and rejects deliberate corruptions. It also builds the full seed-averaging lemma at test depth 4. The original checker verifies 320,612 inferences there, including 73 bounded inductions, with one general proof covering both caps.

## Looking up a single inference

These commands use the original depths. The first addresses a standalone generic derivation. The second uses the **actual weight** from the first wide call of the arithmetic proof. Negative addresses within a call count backwards from its final cut. The third looks up an absolute address in the entire primes proof.

```sh
python3 -m repeated.seek certs/program/steps.txt 42 --proof 1000000000000000
python3 -m repeated.inspect_lk certs/program/steps.txt certs/unbounded.lk \
  --use wide 1 --at 1000000000000000 --at -1
python3 -m repeated.inspect_lk certs/program/steps.txt certs/unbounded.lk \
  --at 11936310379226156771920747784656331
```

The first numbers after an inference name are earlier proof addresses, or the arithmetic axiom number for `pa`. Each `#j` labels one formula or term operand. Use `--operand 1 --path 10` to read the left child of the right child of operand 1. Signs are kept on references. Use `--show-depth 4` to show more syntax. A global lookup scans the compressed input once, retaining offsets and tracking the effect of `keep`. It never scans the preceding expanded proof. Use `--share` with `--use` to index the shorter version of an individual call starting with an empty table of earlier proofs.

[The whole-proof writer](repeated/stream.py) uses the same addresses. It takes a program and the main file and writes literal `check.py` text to standard output. It resolves both kinds of abbreviation, all applications, identities and equality transports, and replaces local references by absolute ones. It retains the source reference tables and works in batches. On a long formula it emits each successive layer using a reference to the previous one. A complete output would be physically impractical. Its full command is `python3 -m repeated.stream certs/program/steps.txt certs/unbounded.lk`. Adding `--share` reuses more subproofs and changes the numbering. Use the lookup commands above to inspect a distant step without printing the stream.

Within one application the writer declares a chain of interval formulas once. It can refer to any earlier layer even after discarding temporary syntax. Suppose $b$ declarations precede the chain and $w$ declarations per layer describe its fixed logical structure. Layer $j$, starting at zero, also needs one multiplication per set bit of $j$ to form its interval length. The declaration for the conjunction after $n$ layers has number

$$
b+nw+\sum_{j<n}\mathrm{popcount}(j).
$$

The writer computes the last term by splitting at powers of two. Below $2^k$ each of the $k$ bits is set exactly half the time. This calculation only locates a previous line in the text. It contributes no axiom or proof instruction.

For a manageable extract use a **test depth**. This intentionally changes the length bound and all nested graph depths. Only the local implication for the changed input is asserted. These tests do not turn the main argument into a proof at a smaller depth.

```sh
python3 expand.py certs/program/steps.txt certs/unbounded.lk certs/sample.lk \
  --sample sum --index 854 --test-depth 2
python3 check.py certs/sample.goal certs/sample.lk
python3 audit_expansion.py certs/program/steps.txt certs/unbounded.lk --test-depth 2
python3 audit_expansion.py certs/program/steps.txt certs/unbounded.lk --addresses
```

[The audit](audit_expansion.py) runs the scaled extractions in separate processes and replays them with the original Python inference rules, memoizing substitution. The address mode uses the original depths and samples 191 lookups per application. It checks that premise numbers go backwards and the operands start with primitive constructors. Adding `--share` to the address command selects the shorter local numbering, with an empty table of earlier proofs for each application. All 3,119 calls in each file passed the depth-2 test, with 476,085,490 inferences checked for primes and 468,771,159 for WPHP. These are regression tests. The address mode does not check the sequents at those addresses.

## How the blocks connect

The key is that the old interval graph occurs **once** inside the new one. At the next layer the proof needs this old formula at several arguments. It also needs identity and equality sequents for those instances. Treating such a sequent as an atomic leaf would be incorrect when the graph is compound. Instead, each layer supplies the actual derivations needed by its successor.

The [compiler](repeated/sections.py) starts with the five elementary template proofs and follows the references backwards from the required results. If a growth step needs a previously computed sequent, the compiler adds it to the requested outputs of the preceding step. It repeats this process until the lists stabilize. This is just a search for a sufficient list. The checker verifies that every requested register is supplied.

* The common prefix and seed establish the [length-one invariant](admissibility.md#2-open-interval-invariant).
* Two versions of growth alternate [sets of bound names](admissibility.md#why-a-fixed-supply-of-variable-names-suffices). Each produces 147 additional registers. A register holds a syntax reference or a sequent proved by earlier steps.
* Composition takes two growth implications as inputs. If the first multiplies the interval length by $p$ and the second multiplies the resulting length by $p$, the composite multiplies the original length by $p p$. The checker processes the 42 successive squares and checks the literal bracketing of each product.
* The last block applies the implication to the seed and restricts the interval to the requested length. The checker compares the resulting singleton with the closed formula at both requested depths.

The program header lists the number of register positions and the size of the common prefix. The five blocks are `seed`, `even`, `odd`, `pair` and `end`. Each has an instruction count and a final row containing the proof reference, conclusion reference and output registers. Zero marks an unused output. References through 100000 are common, and local references start at 100001. The only bookkeeping operations are `arg` for a product term, `input` for a premise of composition or application and `take` for a previous register. They introduce no proof lines. [The interpreter](repeated/instantiate.py) resolves each to an earlier address.

The [logical fragments](repeated/logic.py) handle identity, change of bound names and equality substitution together. The target sequent is $\neg A,B$, optionally with one additional literal $s\ne t$. At a disjunction, weaken each child sequent by the missing disjunct and introduce the disjunction in both premises. The two contexts now agree, so introduce the dual conjunction. At a quantifier, introduce the existential on one side and the universal on the other with the same eigenvariable. Negative polarity exchanges the two sides. Only literals use `id` or `eq`.

## Counting the expansion

```sh
python3 -m repeated.measure certs/program/steps.txt certs/wphp.lk certs/unbounded.lk
python3 -m repeated.profile certs/program/steps.txt certs/wphp.lk certs/unbounded.lk --test
c++ -O3 -std=c++17 repeated/upper.cpp -o certs/upper
certs/upper certs/unbounded.lk
```

The [profile counter](repeated/profile.py) scans verified inputs. It reports exact cut and induction counts for both orders below. It also measures the quantifier rank and bounds the alternating blocks of each induction matrix, including those inside repeated blocks. For the shorter construction run it in the depth-39 build. The optional test compares the shortcut with direct scans of primitive streams at depths 1, 2 and 3.

The output labelled **atomic** treats each graph abbreviation as a single atom. **Literal** expands the original graph and includes a separate row for inductions inside the sums. Each triple gives rank, existential-first level and universal-first level. **Positive** and **universal** give pairs of level estimates for the alternative graphs on pages 8–9 of the report. Those estimates require the accompanying mathematical arguments. The counter alone establishes no translation into a weaker theory.

These are **calculated counts for a particular ordering**. They include cuts and reuse the original proof references. They exclude declarations, address changes and `end`. The last column counts only the bounded induction instances. The base arithmetic axioms do not contribute to that column.

| Numbered expansion | Primitive inferences | Bounded inductions |
| --- | ---: | ---: |
| WPHP | 11,932,899,902,657,133,385,455,201,622,961,216 | 562,951,571,919,763 |
| Primes | 11,936,310,379,226,156,771,920,747,784,656,331 | 562,951,571,919,815 |

The [counter](repeated/measure.py) reads every source instruction. The replay also counts the primitive instructions in each checked block, determines the cost of a paired derivation from the checked graph constructors and adds the contributions as it verifies the main proof. The two calculations agree. For the generic program, one growth step adds four bounded inductions. The shared part and the last block together add six. Thus each copied program uses $4\cdot2^d+6$ inductions. Multiply by 3,087 short and 32 wide calls and add the [body count](README.md#replay-results). This differs from [copying the five templates directly](FACTORED.md#what-was-counted), because pruning and sharing have already removed repeated material.

For a paired derivation let $D(F)$ charge one inference per literal, two per quantifier and five per binary connective, counting occurrences. The seed and clipping together add 50. Each growth layer adds 830. A graph with weight $F$ therefore costs

$$
D(F)+50+830\cdot 2^d.
$$

For example, the old graph starts after 557 inferences within a layer, with 273 more after it. [The lookup algorithm](repeated/layout.py) can use division to skip many such layers at once. This is why an inner inference can be read without visiting trillions of enclosing layers.

The generic program has 1,738,305,812 inferences at depth 17 and 58,326,892,830,290,196 at depth 42. Exactly 45 literal proof leaves in its common prefix mention the weight letter. On substitution, each becomes a derivation of cost $D(F)$. One additional paired derivation matches the specialized statement with the desired binder names. Six existential introductions and a cut complete the specialization. The counter also replaces all 149,879 affected identities and equality transports in each main file.

### Additional sharing

The option `--share` makes three changes to the proof order.

**Reuse a theorem for different numerical inputs.** The [writer](repeated/stream.py) keeps the address of the theorem before it is specialized to the six numerical arguments. The key consists of the rule, the two formal weight variables and the signed weight reference in the source. For example, wide calls 1 and 2 use the same weight with [different caps for a nonempty or empty interval](admissibility.md#why-the-weight-bound-is-outside-the-graph). Both need their own match, six quantifier introductions and a cut. Only the first needs to build the general proof. This leaves 2,037 short and 16 wide general proofs in each file.

**Reuse the inner computation across queries.**

Consider two prefix sums with the same weight and coding parameters. They may ask for different lengths $N$, times $t$ or values $v$. The clipping formula binds a cutoff $e$ by $e=t$. Inside that binder the entire computation uses $e$. In the last growth step, the requested value $v$ goes into the digit test. Each call to the preceding graph uses the same bound names for its start and value. Thus **below the last growth step the two formulas are identical**. This holds even if the original queries disagree in all three arguments.

[The shorter writer](repeated/share.py) uses this fact to share the proof of an identity for the inner formula. It records the address of the last inference of that proof. Later uses point to this address, even across summation calls. The keys compare exact syntax, including parameter and variable names. A transport also depends on the equation and on the direction. If the variable is absent from the inner formula, weakening its identity by the negative equation suffices.

**Reuse the digit tests across layers.** In an inner layer the four digit tests read the initial value, two consecutive entries and the final value. They do not mention the length of the preceding interval. Every second layer uses the same bound names and polarity. Even the final value in these inner layers is a fixed bound variable. Thus the paired derivation for each of the four tests can be cited again. The proofs of these tests cost 183 instructions apiece. [The address calculation](repeated/digits.py) keeps the first two copies on each side of the recursive call and redirects later references to them. Subsequent layers cost $830-4\cdot183=98$ inferences. The outermost layer is still proved separately.

For example, short call 854 in the arithmetic proof has twelve levels of nesting. Its numbered length is 3,899,688,630,168,518,714,742,702,856,620. Sharing identical subproofs inside individual matches gives 1,686,475,558,428,831,186. Sharing the inner formulas across those matches gives 10,951,142,664,402,136. Reusing digit tests gives **1,293,028,016,726,464** for the call in isolation. Even this is far beyond a practical literal replay.

The [upper-bound calculation](repeated/upper.cpp) applies to the present programs and bodies. It does not check proofs. The following bounds on length and exact counts of bounded inductions use the sharing just described.

| Shared expansion | Upper bound on primitive inferences | Bounded inductions |
| --- | ---: | ---: |
| WPHP | 11,062,799,629,543,518,448 | 281,476,044,700,311 |
| Primes | 11,062,799,631,622,286,675 | 281,476,044,700,363 |

The 16 wide proofs alone retain **933,230,285,284,642,416** inferences before charging anything for the 45 replaced leaves per copy. This follows by multiplying 58,326,892,830,290,196 minus 45 by 16. Sharing only the proofs inserted at those leaves cannot make literal replay practical. This is a limitation of the present construction. It says nothing about the shortest possible proof.

For the count, identify each syntax node by its source number and the current replacements for its free weight variables. On entering a nested graph, its two formal places acquire the start and value names assigned to that nesting height. On descending through a binder, discard the replacement for its variable. Equal keys give identical formulas. Separate the cost of a graph into two parts.

* The outside consists of clipping and the last tape. Charge at most 880 inferences, allowing room for one weakening since the seed accounts for 18 of the original 50. For ordinary syntax use 1, 2 and 5 as above. Count each key once per match and sign for an identity. Allow up to twice this for an equality transport, since each sign may also need an identity.
* The inner formula costs $18+2\cdot830+98(2^d-3)$ besides its weight. For identical inner formulas independent of the two external weight arguments charge a single identity globally. The opposite sign gives the same identity sequent. For each body transport allow two additional uses, one per sign. For formulas depending on the external arguments charge separately for the 40 identity leaves, the five equality leaves and the twelve weight occurrences in the conclusion. Each equality leaf may require both directions and an identity.

Finally add the program with the 45 replaced leaves removed once per distinct weight key. Add the six introductions and the cut at every call. In the matched conclusion, the seven outer graph occurrences share their inner formula. Allow one inner formula plus seven outside parts and 375 steps for the remaining syntax. Adding these charges and the ordinary body inferences gives the stated estimates.

## A shorter summation range

The default build uses depth 42 for the wide sums to preserve the original proof files and the comparison with the metaproof. There is a shorter proof of the same sentences. The change is a numerical estimate in the first generator design. There is no change to the short sums.

Put $r=q^{32}$ and $N=rq$, where $1\le q\le h^{2^{11}}$. We must pay for $(N^{2^{20}})^6$ possible seeds. Group the factors in threes before squaring. Since $q^3\le r$,

$$
N^3=r^3 q^3\le r^4=q^{128}.
$$

Squaring 21 times gives

$$
(N^{2^{20}})^6=(N^3)^{2^{21}}\le q^{2^{28}}\le h^{2^{39}}.
$$

[The proof of this estimate](proof/summation/seedcost.py) takes 20,257 ordinary LK inferences, including one bounded induction. The new wide sums use 549,755,813,888 layers each, one eighth as many as before. The powers in the estimate stand for multiplication terms.

Run from `lk/` with a new destination. The first command makes a separate source tree with the new bound and copies the original goals. All subsequent commands run in that tree.

```sh
python3 -m repeated.shorter certs/shorter
cd certs/shorter
python3 prove.py --lemma summation/seedcost
python3 check.py certs/summation/seedcost.goal certs/summation/seedcost.lk
python3 prove.py --jobs 3 --emit
python3 -m repeated.compile_sections certs/program
python3 -m repeated.verify certs/program
python3 -m repeated.measure certs/program/steps.txt certs/wphp.lk certs/unbounded.lk
c++ -std=c++17 -O3 repeated/upper.cpp -o certs/upper
certs/upper certs/unbounded.lk --depth39
certs/upper certs/wphp.lk --depth39
```

Both shorter proofs passed the standard and repeated-block replays against the original goals. The extra arithmetic costs 2,150 inferences in each main file. Before expanding the sums, WPHP has 25,534,721 inferences and primes has 26,198,420. The program files `steps.txt` and `ports.json` are byte-for-byte the same as for depth 42.

The following are calculated sizes after expansion. The numbered lengths are exact for the specified ordering. The lengths with additional sharing are upper bounds. All induction counts are exact for their respective orderings.

| Shorter proof | Primitive inferences | Bounded inductions |
| --- | ---: | ---: |
| WPHP, numbered | 11,523,983,112,899,512,820,118,045,422,007,462 | 70,370,362,676,115 |
| WPHP, shared | at most 1,382,855,389,254,760,790 | 35,185,440,078,487 |
| Primes, numbered | 11,527,393,589,468,536,206,583,591,583,702,577 | 70,370,362,676,167 |
| Primes, shared | at most 1,382,855,391,333,529,017 | 35,185,440,078,539 |

The generic depth-39 derivation has 7,290,861,603,811,604 primitive inferences. Even after sharing, the 16 copies retain **116,653,785,660,984,944** instructions before replacing the 45 predicate leaves in each copy. At a hypothetical billion inferences per second these steps alone would take over three years. A practical line-by-line proof still requires a different way to handle the long sums.
