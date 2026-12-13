# Bounded primes in Lean 4

Revision 15 proves the original goal in [Target.lean](BoundedPrimes/Target.lean). The [paper](paper/idelta0-primes-simplified.md) explains the argument. Start with [UnboundedPrimes.lean](BoundedPrimes/UnboundedPrimes.lean) for the conclusion.

```lean
theorem unbounded_primes_idelta0 : 𝗜𝚫₀ ⊢ unboundedPrimes
```

[PrimeStatements.lean](BoundedPrimes/PrimeStatements.lean) spells out the same conclusion using only the arithmetic language. It also proves the interval bound for x ≥ 6. [PigeonSchema.lean](BoundedPrimes/PigeonSchema.lean) proves the weak pigeonhole schema for arbitrary fixed bounded formulas with parameters. See [STATEMENTS.md](STATEMENTS.md) for the precise formulations.

## Relativized weak pigeonhole principle

The [relativized project](BoundedPrimes/Relativized/) proves the doubling and quantitative theorems of the [separate research draft](../relativized-wphp.pdf) in $I\Delta_0(R)$. See [Targets.lean](BoundedPrimes/Relativized/Targets.lean) for the statements, [Main.lean](BoundedPrimes/Relativized/Main.lean) for the proofs and [Recovery.lean](BoundedPrimes/Relativized/Recovery.lean) for the unconditional arithmetic consequences. [CI/MainAxioms.lean](CI/MainAxioms.lean) checks agreement with the original theorem types and independence from the original WPHP proofs.

## Four squares

[FourSquares](BoundedPrimes/FourSquares/) applies the quantitative weak pigeonhole theorem to Lagrange’s four-square theorem. [Main.lean](BoundedPrimes/FourSquares/Main.lean) proves both first-order sentences in $I\Delta_0$. The folder contains the proof guide, [verification results](BoundedPrimes/FourSquares/verification.txt) and commands for a separate Nanoda check. The original six-theorem export described below predates this application. For a fresh Git checkout without the archive cache, run `bash scripts/setup.sh --skip-project-cache` from this directory.

## Check the exported proofs without building

The archive contains a compressed export of the six principal theorems and their dependencies. Checking it requires neither the compiled project cache nor any dependency download. With Nanoda 0.4.17 available as `nanoda_bin` or supplied via `NANODA_BIN`, run

```bash
bash scripts/check-certificate.sh
```

Alternatively, with the pinned Lean toolchain installed, run

```bash
bash scripts/check-certificate.sh lean
```

The checks use a temporary directory and unpack about 117 MB. See [certificate/README.md](certificate/README.md) for how to regenerate the export. Nanoda checked 15,859 declarations with only `propext`, `Classical.choice` and `Quot.sound` permitted. The checker prints underscores where the pretty printer omits proof bodies. The exported file contains the proof terms. A proof export lets a checker validate the declarations it contains. Review the statements and rebuild from sources to check the correspondence with the project independently.

## First project build on Linux

You need Git, curl, a recent Python 3, Bash, and [Elan](https://lean-lang.org/install/manual/). Elan reads the project's `lean-toolchain`. On this Linux test machine the compiler and project dependencies took about 11 GiB together. Aim for 20 GiB of free space before setup to leave room for installation and builds. The first run downloads dependencies and caches. No paid API or GPU is needed to check the proofs.

If Elan is missing, the official installer is available with the commands below. Inspect the downloaded script first if you prefer. Skip this step if you have Elan.

```bash
curl -fsSL https://elan.lean-lang.org/elan-init.sh -o elan-init.sh
sh elan-init.sh -y --default-toolchain none
source "$HOME/.elan/env"
```

From inside the extracted project, run

```bash
bash scripts/setup.sh
```

This fetches caches for the mathlib imports used in this revision and for Foundation, restores the included project cache on matching Linux x86-64 machines, and runs verification. The Foundation cache is optional. A source build can be much slower. If memory is tight, try `LEAN_NUM_THREADS=2 bash scripts/setup.sh`. Retain the local `.lake` folder for the next session. Do not commit it.

### Reuse the compiled modules

Use the archive only if you trust its source. Compiled Lean files can run code. The optional project cache under `cache/` contains the project's compiled outputs, including 378 modules and the aggregate import. Dependencies are obtained separately. The restore script checks the exact Lean version and the archive checksum. It preserves any existing local project build. For source-only checking, use a fresh extraction and run `bash scripts/setup.sh --skip-project-cache`.

After the initial setup, use `lake --no-build build --wfail` to check cache freshness without compiling anything. When editing a module, `lake build BoundedPrimes.SectionSixCurves --wfail` or the corresponding module name checks changed dependencies and reuses up-to-date outputs. Normal verification uses Lake's incremental build and then independently replays exported proofs.

## Everyday workflow

| Action | Command |
| --- | --- |
| Check an edited file after building its imports | `lake env lean BoundedPrimes/Transcript.lean` |
| Build, treating warnings as errors, and check the axiom lists | `bash scripts/verify.sh` |
| Also export the declarations and replay them through Lean's kernel | `bash scripts/verify.sh --replay` |
| Additional sandboxed project check on a compatible Linux host with bubblewrap | `lake check` |

The scripts run local code and are intended for a trusted checkout. Replay checks the declarations named in Audit.lean. It does not sandbox the build or establish that a statement captures the intended mathematics. The separate sandboxed check could not run in the development container because nested bubblewrap was restricted. [Revision 15 verification](verification.txt) records the incremental build, final audit, kernel replay and cache test. The pilot log and verification logs for v2 through v14 are historical.

## What Lean has checked

The following table lists milestones. The final audit and kernel replay covered 1,473 named declarations. The entry points below state their actual hypotheses.

| Part | Entry points | Scope |
| --- | --- | --- |
| Goal | `idelta0_iff_target`, `idelta0_iff_allModels` | Equivalence of the provability goals in the two presentations of bounded induction and the all-models formulation |
| Goal | `primes_target`, `unbounded_primes_idelta0`, `primes_expanded` | The original target, the explicit theory and the expanded arithmetic sentence |
| §1.2 | `prime_gap_compression`, `prime_above_six`, `prime_bound_idelta0` | The injection from a gap, its contradiction and the first-order interval theorem |
| §1.2 | `primeDivisor_idelta0` | Every number greater than one has a prime divisor |
| §1.3 | `binary_field`, `decoder_field` | Arithmetic on binary words by a quadratic tower with bounded multiplication certificates and definable inversion |
| §4 | `missed_update`, `update_idelta0` | A decoder cannot realize every single-word edit |
| §6.3 | `message_bounded`, `message_idelta0` | Bounded formula selecting the first missed edit and returning the entries of the resulting message |
| §1.1 | `iteration_bounded`, `iteration_idelta0` | Fixed-depth iteration of a time-dependent bounded transition, with explicit short power witnesses |
| §1.1 | `pack_words`, `packed_ext`, `comprehension_idelta0` | Packing, extensionality, and unique bit comprehension at an available width |
| §1.1 | `poly_bounded`, `models_polySentence_iff`, `poly_sum_idelta0` | One bounded prefix-sum graph for each bounded input formula and fixed polynomial exponents. The size proof supplies all internal power witnesses |
| §§1.1, 5 | `uniform_sums`, `DoubleSum.swap`, `sum_reindex`, `sum_cauchy`, `sum_union`, `avoid` | Interchange of short sums, reindexing along a definable bijection, nonnegative Cauchy–Schwarz, union bound, and simultaneous avoidance |
| §2 | `exact_tree`, `seed_trees` | Exact averaging for a short space of seeds, uniform in an additional predicate parameter |
| §2 | `xor_bits`, `subcube_bijection`, `subcube_discrepancy` | The XOR action and both signs of (2) with the error term 2tη, for short coordinate masks on a common scale, including the bijection with the subcube |
| §3 | `subcube_count`, `completion_count`, `forbidden_count`, `greedy_list` | Exact counts of free coordinates, upper bound on forbidden words, and a packed list by bounded induction |
| §3 first pass | `first_design`, `first_design_idelta0`, `eval_positionFormula` | Paper's first design with explicit size estimates, a canonical least code, and a bounded position query |
| §5.1 | `decoder_polynomials`, `WordField.polynomial_agreement` | Grid, field and code sizes and a root bound at possibly nonstandard degrees |
| §5.2 | `DecoderScale.correlation`, `WordField.curve_permutation`, `WordField.competitor_change` | Inner product estimate, pairwise uniform sampling and transport of the scored competitor event |
| §5.2 | `WordField.candidate_formula`, `WordField.failure_formula`, `WordField.curve_recovery` | Uniform bounded decoder and failure tests with conditional per-bit recovery |
| §6.1 first pass | `first_hybrid_pass`, `Design.earlier`, `seed_test_split` | Exact seed tests, failure implies a fixed subcube with the same discrepancy threshold, and the dependence on fewer than e overlapping positions |
| §3 second pass | `cubic_unique`, `integer_design`, `second_design` | At most three overlaps and 16 table bits per row using integer polynomials |
| §6.1 | `pack_overlap_tables`, `BadSlice.predict`, `first_predictor_pass`, `second_predictor_pass` | From a failed estimate to one bounded predictor description, with an explicit error budget in the approximate case |
| §§6.2–6.3 | `single_decoder_total`, `LocalRecovery.reconstruct`, `Coding.hard` | Construct the decoder for a supplied candidate test. Derive a common description from per-location error bounds, then apply the missed update |
| §6 | `section_six_from_pointwise`, `section_six_uniform` | Both passes of (9) in arbitrary models conditional on the two local coding inputs |
| §§5–6 | `DecoderScale.point_code`, `section_six_from_curves` | Reduce both passes to interpolation and the failure count on the actual curve space |
| §5.1 | `DecoderScale.interpolation` | Uniform grid encoder with coded restrictions to quadratic curves |
| §5.2 | `DecoderScale.miss_bound`, `DecoderScale.list_bound`, `DecoderScale.rate` | Both error estimates and the actual per-location bound |
| §6 | `additive_counting`, `suffix_counting`, `uniform_counting` | Equation (9), with the coding inputs proved and a common denominator for indexed families |
| §7.1 | `MeanTree.compare`, `Brief.weighted_tree`, `grid_average` | Propagate comparisons by bounded induction and form short weighted sums and threshold trees |
| §7.1 | `transposition_mean`, `shear_counting`, `indicator_sections` | Swaps of any pair of bits, controlled XOR and short sections on the same cube |
| §§7.1, 9 | `Estimates.exact_count`, `initial_density`, `subsingleton_density` | Exact comparison for available running counts, including the two types of intervals used at the ends of the induction |
| §7.2 | `MeanTree.telescope`, `reveal_energy`, `shift_cancel`, `ShiftFamily.energy` | Pointwise telescope, cancelling coordinates and comparison of the full square with the diagonal in both families |
| §7.2 | `ShiftFamily.interior_energy`, `MotionFrame.combined`, `spectral_gap` | Compare the shifted diagonal, combine the two groups of moves and prove the cleared gap estimate |
| §7.2 | `arbitrary_supply`, `spectral_counting` | Independent high parameter bits and explicit error at any short precision |
| §7.3 | `lazy_contraction`, `dyadic_decay`, `mean_drift`, `walk_counting` | Contraction, block induction and drift for one uniformly defined sequence satisfying the step equations |
| §§7.3, 8 | `mixed_product`, `intersection_mixing`, `curve_mixing` | Mean product and average intersection for exact walk counts with a pairwise independent field label |
| §8.1 | `column_setup`, `column_run_defined`, `ColumnRoom.simulate` | A bounded graph and unique long output for updates compatible with evaluation in columns |
| §8.1 | `MovePlan.iterate`, `read_move`, `prescribed_walks` | Concrete shifts, flips and idle moves on all words, starting vertices and times |
| §§7.3, 8 | `WordPaths.count_step`, `WordPaths.permutation`, `walk_mixing` | Exact recurrence, inverse graphs and (14) for two arbitrary bounded predicates |
| §8.1 | `reduce_letter`, `WordPaths.reverse_segment`, `shrinking_projections`, `Projector.append_label` | One bounded graph, totality, uniqueness and composition for all depths |
| §8.2 | `shared_mixing`, `PairMix.marginal`, `ImageBound.sum_sections`, `high_compare` | Bounds on moved sections and ordered intersections and comparison with the original root |
| §8.2 | `one_block_density`, `density_inequality`, `DensityData.density_step` | The integer form of (16) under the stated numerical and tree hypotheses |
| §9 | `IntervalFrame.interval_induction`, `PigeonScale.bound`, `pigeon_instance` | Bounded induction over all projected intervals with every numerical input discharged |
| §9 | `weak_pigeonhole`, `relational_weak_pigeonhole` | Bound for arbitrary model elements and bounded-definable graphs |
| §10 | `pigeon_idelta0`, `double_pigeonhole_idelta0` | Universally closed first-order schemata for bounded formulas with parameters |

## How to read the project

Start with [Target.lean](BoundedPrimes/Target.lean) and [Schema.lean](BoundedPrimes/Schema.lean). Foundation's `IDeltaZero_equiv_ISigmaZero` connects `𝗜𝚫₀` with `𝗜𝚺₀`. Each principal schema has a separate semantic evaluation lemma so its content can be inspected without expanding every first-order connective. [Audit.lean](Audit.lean) displays those evaluations and the assumptions used by the audited declarations.

The pins are Lean 4.36.0 and [Foundation at 14119ba5](https://github.com/FormalizedFormalLogic/Foundation/tree/14119ba5988abb0b18853362c94f7cde76673b50). The project uses Foundation's arithmetic language, partial exponential graph, bounded definability classes, induction rules, soundness and completeness. The Lean axioms in the audit belong to the metatheory. They do not appear among the arithmetic assumptions.

## Review

[HANDOFF.md](HANDOFF.md) records the verification commands and limitations. The main remaining questions concern independent reproduction and review of the formal statements and exposition.
