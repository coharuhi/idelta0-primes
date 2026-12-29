# Bounded primes in Lean 4

[Revision 17](../revision-17/idelta0-primes-proof.md) uses one proof of the relativized weak pigeonhole principle for all the arithmetic results. See the [PDF](../revision-17/idelta0-primes-proof.pdf), [formal statements](STATEMENTS.md), [proof guide](BoundedPrimes/Relativized/) and [verification record](verification.txt).

## The proof and its applications

| Step | Where to start |
| --- | --- |
| First-order language, equality and bounded induction with a binary predicate | [Language](BoundedPrimes/Relativized/Language.lean) and [Models](BoundedPrimes/Relativized/Models.lean) |
| Doubling and quantitative WPHP | [Targets](BoundedPrimes/Relativized/Targets.lean) and [Main](BoundedPrimes/Relativized/Main.lean) |
| Arithmetic sentences and their semantics | [PigeonStatements](BoundedPrimes/PigeonStatements.lean) |
| Interpreting a bounded arithmetic graph | [Interpretation](BoundedPrimes/Relativized/Interpretation.lean), [Specialization](BoundedPrimes/Relativized/Specialization.lean) and [Recovery](BoundedPrimes/Relativized/Recovery.lean) |
| Public arithmetic theorems | [PigeonSchema](BoundedPrimes/PigeonSchema.lean), [WeakPigeonhole](BoundedPrimes/WeakPigeonhole.lean) and [RelationalPigeonhole](BoundedPrimes/RelationalPigeonhole.lean) |
| Unbounded primes and the interval bound | [Target](BoundedPrimes/Target.lean), [UnboundedPrimes](BoundedPrimes/UnboundedPrimes.lean) and [PrimeStatements](BoundedPrimes/PrimeStatements.lean) |
| Lagrange's four-square theorem | [FourSquares](BoundedPrimes/FourSquares/) and [Main](BoundedPrimes/FourSquares/Main.lean) |

The statements use the syntax and provability relation of [Foundation at 14119ba5](https://github.com/FormalizedFormalLogic/Foundation/tree/14119ba5988abb0b18853362c94f7cde76673b50). The proof works in arbitrary models and applies first-order completeness. The arithmetic consequences are stated in Foundation's literal `𝗜𝚫₀`. See §10 of the paper for the scope of the verification.

## Summation in the generated proofs

The [two original generated certificates](../lk/) use LK with two summation macros. Neither file is pure LK. [Provability.lean](BoundedPrimes/LK/Provability.lean) separately proves the conditional summation theorems for every bounded weight formula in each language. See the [statements](STATEMENTS.md#summation-in-the-lk-certificates) and [comparison test](../lk/admissibility.md#5-what-lean-verifies). Lean does not check the generated certificates or verify an algorithm that expands them.

The [primitive doubling certificates](../primitive/README.md) are separate, complete LK proofs checked outside Lean. The one-shear manuscript has a different proof.

## First build

Use Git, curl, Bash, Python 3 and [Elan](https://lean-lang.org/install/manual/) on Linux. The pinned Lean toolchain and dependencies require several GiB. Allow about 20 GiB of free space. From the repository's `lean/` directory, run

```bash
bash scripts/setup.sh --skip-project-cache
```

This downloads the relevant dependency caches, builds the project and runs the audit with replay. The Foundation cache is optional. If memory is tight, try `LEAN_NUM_THREADS=2 bash scripts/setup.sh --skip-project-cache`. Keep the local Lake build for incremental work. The project requires no paid service.

## Incremental checks

Run these commands from `lean/` in a trusted checkout. Lake reuses unchanged dependencies.

| Purpose | Command |
| --- | --- |
| Check the unrestricted proof alone | `lake build BoundedPrimes.Relativized.Main --wfail` |
| Build the project and check all audited axioms | `bash scripts/verify.sh` |
| Also export and replay the audited declarations | `bash scripts/verify.sh --replay` |
| Confirm that all targets are up to date | `lake --no-build build --wfail` |
| Check the ten conclusions with Nanoda | `bash scripts/check-certificate.sh` |
| Replay those ten with Lean's kernel | `bash scripts/check-certificate.sh lean` |

The last two commands require a completed build. They export the declarations listed in [nanoda.json](scripts/nanoda.json) to a temporary directory. For the independent check, install Nanoda as `nanoda_bin` or set `NANODA_BIN` to its path. Underscores in Nanoda's printed statements abbreviate proof bodies included in the export.

To reproduce the [CI](../.github/workflows/lean.yml) checks of statements, dependencies and axioms, run

```bash
lake env lean CI/MainAxioms.lean > /tmp/bounded-primes-axioms.txt
python3 CI/check_axioms.py /tmp/bounded-primes-axioms.txt
```

[MainAxioms.lean](CI/MainAxioms.lean) compares recovered types, including implicit arguments, and checks each application for a dependency on the general theorem and the interpretation of induction. [Audit.lean](Audit.lean) covers the intermediate results. Both audits allow only `propext`, `Classical.choice` and `Quot.sound` in the Lean metatheory.

See [HANDOFF.md](HANDOFF.md) for the current review boundary. The pilot and numbered logs describe earlier revisions. No old certificate or prebuilt project archive is needed for these checks.
