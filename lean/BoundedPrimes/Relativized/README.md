# Relativized weak pigeonhole principle in Lean

[Main.lean](Main.lean) proves both unrestricted statements in the [unified paper](../../../revision-17/idelta0-primes-proof.pdf). The definitions in [Targets.lean](Targets.lean) are unchanged. The namespace is `FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized`.

```lean
theorem doubling_provable : theory ⊢ doubling
theorem quantitative_provable (a : ℕ) : theory ⊢ quantitative a
```

Write $[m]$ for the integers $0\le i<m$. Totality means that each input in $[m]$ is related to at least one output in $[b]$. A collision means that two distinct inputs share an output in $[b]$. An input may have several outputs.

* **Doubling.** For every $b>0$, any total relation from $[2b]$ to $[b]$ has a collision.
* **Quantitative bound.** Fix an external natural number $a$. For $X>1$ let $H=\lfloor\log_2 X\rfloor$. Totality and the absence of collisions imply

$$
H^a m \le (H^a+1)b.
$$

There is no bound on $b$ or $m$ in terms of $X$. Taking $X=4$ and $a=1$ gives $4b\le 3b$ under the hypotheses of a collision-free doubling example.

## What the proof assumes

[Language.lean](Language.lean) adds one binary predicate to the language of arithmetic. The theory consists of equality, the lifted axioms of Foundation's $I\Sigma_0$, and induction with parameters for bounded formulas in the expanded language. The function symbols are unchanged. [Models.lean](Models.lean) proves the correspondence with all models of this theory, using Foundation's soundness and completeness theorems.

The relation need not be arithmetically definable. Its own atom witnesses bounded definability in the expansion (`query_defined`). In [Pigeonhole.lean](Pigeonhole.lean), `bounded_pick` chooses the least related output below $b$, using $b$ as a default when there is none. For a total relation on $[m]$ this default never occurs on $[m]$. If two selected outputs agree, the original inputs share an output. The proof map in the paper uses this reduction before the induction on intervals.

## Proof guide

| Step | Where to inspect it |
| --- | --- |
| Bounded substitution and definability | [Substitution](Substitution.lean), [Rules](Rules.lean) and [Trees](Trees.lean). The automation rule `Proof.iff_defined` proves bounded definability by forming both implications and their conjunction. |
| Short computations | [IterationSchema](IterationSchema.lean), [Packing](Packing.lean) and [PolySum](PolySum.lean) give the first-order schemas. [Sums](Sums.lean) proves monotonicity and `DoubleSum.swap` for running sums whose graphs may use the predicate. |
| Update and message | [Update](Update.lean), [Message](Message.lean) and [Schema](Schema.lean) construct the missed change for the bounded decoder. |
| Generator and reconstruction | [Predictors](Predictors.lean), [Passes](Passes.lean) and [Hardness](Hardness.lean) give the two generator passes. [Moments](Moments.lean) and [Lists](Lists.lean) prove the miss and competitor bounds for the decoder. |
| Uniform averaging | [Supply](Supply.lean) proves `uniform_counting`. The common denominator is chosen before the bounded predicate. |
| Mixing and projection | [Gap](Gap.lean) proves the spectral estimate. [Mixing](Mixing.lean), [PathsLong](PathsLong.lean) and [Projections](Projections.lean) provide the walks and shrinking projections. |
| Interval induction | [Density](Density.lean) proves `density_step`. [Intervals](Intervals.lean) bounds projected preimages. [Pigeonhole](Pigeonhole.lean) gives `Proof.weak_pigeonhole` and the relational consequence. |
| First-order conclusions | [Main](Main.lean) applies the model inequality to the new atom. [Targets](Targets.lean) gives the sentence equivalences used to conclude provability. |

[ShortPigeonhole.lean](ShortPigeonhole.lean) separately proves the exact collision result for $m>b$ when $b\le H^a$. For arbitrary $b$, the unrestricted proofs above never assume that $2^b$ exists.

## Recovering the arithmetic statements

[Interpretation.lean](Interpretation.lean) proves that a bounded arithmetic interpretation of the extra predicate validates expanded induction. [Specialization.lean](Specialization.lean) proves conservativity for arithmetic sentences and the transfers to the original schemas, including $X=0,1$. [Recovery.lean](Recovery.lean) supplies the two proofs from [Main.lean](Main.lean).

| Original theorem | Theorem with the same Lean type |
| --- | --- |
| `pigeon_idelta0` | `recovered_pigeon_idelta0` |
| `double_pigeonhole_idelta0` | `recovered_double_pigeonhole_idelta0` |
| `weak_pigeonhole` | `recovered_weak_pigeonhole` |

The first two use the original sentences and Foundation's literal $I\Delta_0$ proof relation. The third is the model inequality for an arbitrary short coefficient. [CI/MainAxioms.lean](../../CI/MainAxioms.lean) compares types including binder order and implicit arguments. It also checks that the original theorem names and both number-theoretic applications now use the general proof. The public names are retained in [PigeonSchema](../PigeonSchema.lean) and [WeakPigeonhole](../WeakPigeonhole.lean).

## Scope and verification

The first-order conclusions use completeness. The export contains Lean proof terms. Extracting explicit first-order derivation trees and formalizing the propositional translation in §11 of the paper remain separate tasks.

The [verification record](../../verification.txt) includes the statement checks, kernel replay and an independent Nanoda check covering both unrestricted theorems and their arithmetic applications. The permitted Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. No additional axiom or proof placeholder is used.

Follow the [setup instructions](../../README.md) with the pinned toolchain. From `lean/` run

```bash
lake build BoundedPrimes.Relativized.Recovery --wfail
bash scripts/verify.sh --replay
lake env lean CI/MainAxioms.lean > /tmp/relativized-axioms.txt
python3 CI/check_axioms.py /tmp/relativized-axioms.txt
```

For the combined export run `bash scripts/check-certificate.sh` after building the project. Its [configuration](../../scripts/nanoda.json) lists all ten conclusions. To check only the two unrestricted results, use the smaller [configuration](nanoda.json) in this directory.

```bash
set -e
work="$(mktemp -d)"
cp BoundedPrimes/Relativized/nanoda.json "$work/"
lake env leanexport BoundedPrimes.Relativized.Main -- \
  FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.doubling_provable \
  FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.quantitative_provable \
  > "$work/relativized.ndjson"
(cd "$work" && nanoda_bin nanoda.json)
rm -f "$work/relativized.ndjson" "$work/nanoda.json"
rmdir "$work"
```
