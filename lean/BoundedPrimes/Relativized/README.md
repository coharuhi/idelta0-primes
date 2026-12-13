# Relativized weak pigeonhole principle in Lean

**Work in progress.** The [research draft](../../../relativized-wphp.pdf) proposes two theorems about a binary relation $R$. Both unrestricted goals remain open here. The proofs below concern their prerequisites and a restricted pigeonhole theorem.

## What has been proved

For every fixed natural number $a$, [ShortPigeonhole.lean](ShortPigeonhole.lean) proves the following sentence in $I\Delta_0(R)$. Write $H=\lfloor\log_2 X\rfloor$ with $H=0$ at $X=0$. If $b\le H^a$ and $b<m$, every total relation from $[m]$ to $[b]$ has a collision. An input may have several outputs. A collision requires two **distinct** inputs with a common output.

```lean
theorem short_pigeonhole_provable (a : ℕ) : theory ⊢ shortPigeonhole a
```

The proof restricts to the first $b+1$ inputs. For each $k\le b$ it counts the inputs that reach at least one of the first $k$ holes. In the absence of a collision the count can rise by at most one when hole $k$ is added. The induction in `census_step` retains a witness whenever the count rises. A second increase for the same hole would give a collision. The count starts at zero and ends at $b+1$, which is impossible in $b$ steps.

The bound on $b$ is essential to this proof. In a nonstandard model there may be no $X$ with a large enough logarithm. Taking $X=2^b$ for arbitrary $b$ would assume precisely the kind of power whose existence is unavailable. The draft's doubling theorem allows arbitrary positive $b$.

## How to inspect the formalization

The namespace is `FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized`.

| Component | Where to check |
| --- | --- |
| Language and induction | [Language.lean](Language.lean) adds one binary symbol, keeps arithmetic terms unchanged and allows the symbol in bounded induction with parameters. |
| Theory and models | [Models.lean](Models.lean) proves `provable_iff` using Foundation's first-order soundness and completeness. The interpretation of the extra symbol need not be arithmetically definable. |
| Statements of Theorems 1 and 2 | [Targets.lean](Targets.lean) gives `doubling_iff` and `quantitative_iff`. Each identifies the corresponding model-theoretic goal. |
| Bounded substitution | [Substitution.lean](Substitution.lean) and [Rules.lean](Rules.lean) handle graphs in the expanded language with arithmetic term bounds. |
| Short computations, §2.1 | [IterationSchema.lean](IterationSchema.lean), [Packing.lean](Packing.lean) and [PolySum.lean](PolySum.lean) prove `iteration_provable`, `comprehension_provable` and `poly_provable`. |
| Missed update, §3 | [Update.lean](Update.lean) proves the semantic result. [Schema.lean](Schema.lean) proves `update_provable` for every fixed bounded decoder formula. |
| Missing message, part of §5.2 | [Message.lean](Message.lean) selects the first missed change. [Schema.lean](Schema.lean) constructs its bounded message formula and proves `message_provable`. |
| Exact short case | [ShortPigeonhole.lean](ShortPigeonhole.lean) gives the sentence, its interpretation in `models_shortPigeonhole_iff` and the proof above. |

For the prefix sums, `poly_correct` spells out the hypotheses. For fixed $a,c$, the input length is at most $H^a$, each entry is below $X^{c+1}$, $X>0$, and $H$ meets an explicit standard cutoff. The construction provides a single bounded graph for all prefixes. The short pigeonhole proof enlarges the ambient parameter to meet the cutoff.

## What remains

The next step is to turn the prefix-sum formula into rules for comparing and interchanging short sums of oracle-defined functions. The local reconstruction, uniform averaging, mixing, projections and interval argument still need expanded-language proofs. The proposed propositional consequences in §9 are outside the current checks.

## Reproduce the checks

Use the pinned toolchain and [setup instructions](../../README.md) in `lean/`. From that directory run

```bash
lake build BoundedPrimes.Relativized.ShortPigeonhole BoundedPrimes.Relativized.Schema --wfail
bash scripts/verify.sh --replay
lake env lean CI/MainAxioms.lean > /tmp/relativized-axioms.txt
python3 CI/check_axioms.py /tmp/relativized-axioms.txt
```

The replay uses the declarations named in [Audit.lean](../../Audit.lean). The CI audit includes the six first-order results above alongside the original principal theorems.
