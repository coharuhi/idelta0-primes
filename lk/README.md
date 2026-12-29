# Relativized weak pigeonhole principle (WPHP)

**29 December 2026.** The [primitive proof and replay instructions](../primitive/README.md) now cover the full doubling theorem with a free relation. The multiset derivation has 115,472,649 LK inferences, including 2,948 bounded inductions. Every weakening and contraction is explicit. No counting instructions remain. A second presentation uses set sequents and general identity, with 42,463,810 inferences and the same arithmetic rules. These results concern WPHP(R) itself.

## Earlier builds

**[See the exact statements that the checker verifies](STATEMENTS.md)** · [Python specification](statements.py)

**Main theorem.** In $I\Delta_0(R)$, let $n>0$. If each of $2n$ inputs is related by $R$ to at least one of $n$ outputs, two distinct inputs share an output. The relation $R$ is arbitrary and may occur in bounded induction formulas. This is the **doubling** form of WPHP. The [stronger quantitative schema](../lean/BoundedPrimes/Relativized/Main.lean) is in the separate Lean development.

**Application.** A second proof in $I\Delta_0$ gives a prime above every number and a prime in $(a,a^{11}]$ whenever $a\ge 6$. It includes the required pigeonhole argument in the language of arithmetic. [How WPHP yields primes](PRIMES.md)

**The two earlier outputs use extended LK.** Both use one-sided LK with arithmetic axioms and bounded induction, share subproofs and retain [two summation macros](#what-s-and-g-mean). The primitive checker alone cannot replay these files. Each macro is a [provable schema](../lean/BoundedPrimes/LK/Provability.lean). The default replay checks a shared derivation of the schemas and their instantiations. The [primitive expansion](REPEATED.md) now has a program, an inference index and separate counts. A full line-by-line replay of that particular expansion was out of reach.

A [second format](FACTORED.md) includes the proofs of both summation theorems inside each certificate. Its [reader](factored_check.py) checks general bounded definitions and substitution and has no built-in summation rule. The same guide gives [small primitive proofs](FACTORED.md#literal-expansions) checked by the unchanged [check.py](check.py). The [LK workflow](../.github/workflows/lk.yml) rebuilds and checks both formats from source.

The [repeated-block replay](REPEATED.md) derives the two conclusions from a small program of primitive instructions. The same program can be run literally. Two arithmetic applications from the prime proof have been checked line by line at the original short depth. The wide construction is checked by verifying the repeating blocks and their connections. No WPHP or summation axiom is added. A [shorter construction](REPEATED.md#a-shorter-summation-range) reduces the number of layers in each wide sum by a factor of eight.

## Quick start

From the repository root, on Linux with Python 3.11 or later and g++ with C++17 support, run

```sh
cd lk
python3 verify.py targets
python3 example.py
python3 prove.py
```

The first command checks the displayed formulas against the small goal files. The second prints and checks an eight-inference proof of equality symmetry. The third generates and checks both full proofs offline. A shallow clone or a source download suffices. No Lean installation, previous proof, Git history or network connection is needed.

Budget roughly an hour for a full build and replay on a machine like the one used for testing (Linux, four writers, about 10 GiB of RAM). Allow several GiB of temporary disk space. Use `--jobs 1` to serialize the writers. The default is three workers. The build reclaims intermediate proofs after their last use and removes the remaining temporary files on exit.

## Inspect the proof text

| Command from `lk/` | Result |
| --- | --- |
| `python3 prove.py wphp --emit` | Generate and check WPHP, keeping `certs/wphp.lk` and the summation inputs |
| `python3 prove.py --emit` | Generate and check both proofs, also keeping `certs/unbounded.lk` and the reduction |
| `python3 verify.py` | Replay both saved proofs independently of the writers |
| `python3 verify.py wphp` or `python3 verify.py primes` | Replay one saved proof |
| `python3 prove.py rules` | Build and check the two derived summation rules alone |
| `python3 prove.py reduction` | Generate and check the prime reduction with its WPHP premise explicit |

For a smaller example from the actual proof, generate just the restriction lemma. The first command only generates it. The second checks the emitted inferences against the emitted formula.

```sh
python3 prove.py --lemma amplification/restrict
python3 check.py certs/amplification/restrict.goal certs/amplification/restrict.lk
head -n 40 certs/amplification/restrict.lk
```

Use `python3 prove.py --list` for all module names. The final theorem checks have their own independently specified targets.

## From tactics to LK

[example.py](example.py) shows the interface. In [write.py](write.py), a `Fact` tracks a formula, its open hypotheses and the inference that proves the sequent. Functions such as `intro`, `cases`, `rw`, `apply` and `induction` emit the corresponding LK steps. [Arithmetic](arithmetic.py), [polynomial identities](polynomial.py) and [bounded summation](derive_rules.py) build on these operations.

The [proof modules](proof/) are organized by subject. Each chapter's `theory` lists its lemma writers and their inputs. A name imports a proof, while `?` requests only its formula. A `use` line resolves shared Python module names. An optional `=` gives a custom writer invocation with `out` for the output file. Prefixes `+` and `~` request pruning with the C++ and Python compactors respectively.

The [last WPHP step](proof/doubling/doubling_full.py) closes the hypotheses of [the concrete argument](proof/doubling/materialized.py) by cuts. The [linker](proof/logarithms/combine_streams.py) follows the [lemma dependencies](proof/doubling/catalog.py). The [compactor](proof/compact_large.cpp) shares identical subproofs and eliminates unreachable steps. The [prime application](concrete.py) substitutes an arithmetic formula for the relation and [joins the proofs](assemble.py).

## What S and G mean

The proof repeatedly needs running totals for short sequences of bounded weights. The graph definitions let a later sum refer to an earlier one. Writing out even one wide graph would nest $2^{42}$ growth steps.

`S` and `G` abbreviate bounded formulas. Write $F(i,r)$ for the graph of a weight $w(i)=r$. With the other arguments suppressed, $S(t,v)$ or $G(t,v)$ says that $v$ is the prefix sum at $t$, for $t\le N$. The corresponding proof instructions are `sum` and `wide`.

Each is a **schema of conditional theorems**. For each fixed bounded $F$ with any additional number parameters, the instruction gives one first-order implication. The theory has no sum axiom and does not quantify over formulas. Its hypotheses include the coding conditions on $h,B,U,b$, total and single-valued weights below $B$ with cap $K$, and enough room for both the length and the sum. Under these hypotheses the prefix value $P(t)$ exists uniquely below $B$, is at most $NK$, and satisfies

$$
P(0)=0,\qquad P(t+1)=P(t)+w(t)\quad(t<N).
$$

The length bounds come from a fixed number of squarings. Set $p_0=h$ and $p_{d+1}=p_d p_d$. The short rule uses $d=17$ and the wide rule $d=42$. Both require $N\le p_d$ and $p_d K<B$. Each $p_d$ here is a fixed multiplication term. There is no assumption that arbitrary exponentiation or arbitrary summation is total.

[The derivation](derive_rules.py) starts from five primitive LK proofs, composes the growth step with itself and records the explicit bounded definitions and substitutions. [The admissibility argument](admissibility.md) explains how to eliminate the abbreviations, including inside induction and equality steps. Neither final statement contains either abbreviation.

## What the checker does

The [C++ checker](prime_verify.cpp) constructs the expected conclusions independently and checks the inferences in order. Each final sequent must contain exactly the expected formula. Arithmetic replay rejects any declaration of $R$. See [the text format](FORMAT.md) for the syntax, proof references and `keep` instructions.

The default [verification command](verify.py) first checks the five templates with [open_lk.py](open_lk.py). It then [replays the rule derivation](trace_check.py) using [schema_kernel.py](schema_kernel.py) and passes the resulting patterns to the C++ checker. At each use the checker validates the arguments and instantiates the corresponding implication. Running the C++ binary with externally supplied patterns would skip the derivation check.

This adds the bounded-definition and substitution machinery to the trusted code. The [independent Lean metaproof](../lean/STATEMENTS.md#summation-in-the-lk-certificates) establishes boundedness of the graph and first-order provability of each implication. The [comparison test](admissibility.md#5-what-lean-verifies) checks the syntax on small expansions and the recurrence at all 42 stages. The parser, checker and conversion of a complete proof to primitive LK remain outside the Lean verification.

## Replay results

**The following table counts the original files before expansion.** Each `sum` or `wide` contributes one inference. The induction row counts explicit `ind` lines. It excludes inductions inside the derivations of the macros. Shared subproofs count once. For the corresponding primitive counts and a bound with additional proof sharing, see [Counting the expansion](REPEATED.md#counting-the-expansion).

| | Relativized WPHP | Primes |
| --- | ---: | ---: |
| Shared proof inferences | 25,532,571 | 26,196,270 |
| Bounded induction instances | 2,681 | 2,733 |
| Syntax declarations | 9,358,542 | 9,526,763 |
| `sum` / `wide` uses | 3,087 / 32 | 3,087 / 32 |
| Proof bytes | 822,011,995 | 843,117,589 |

The WPHP file selects `end 33653` after the last `keep`. In the prime file the conjunction and the two projections have references 616350, 616353 and 616356 after the last `keep`. The final `end` selects unboundedness.

After `python3 prove.py --emit`, use `python3 verify.py negative` for rejection tests and `sha256sum -c GENERATED.sha256` to compare the 25 generated files. The source manifest `SHA256SUMS` can be checked before generation. The separate Python replays are `python3 verify.py wphp-python` and `python3 verify.py python`. The latter checks the final unboundedness sequent. The C++ replay also checks the bound and conjunction.
