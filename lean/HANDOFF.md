# Review the bounded-primes project

Revision 15 closes the original target. Read §10 of the paper and [STATEMENTS.md](STATEMENTS.md). The final theorems are in UnboundedPrimes.lean, PrimeStatements.lean and PigeonSchema.lean. Preserve the definitions of unboundedPrimes, Target and AllModels.

## Relativized WPHP, first milestone

The [relativized folder](BoundedPrimes/Relativized/) implements the expanded theory and proves the short computation, missed-update, missing-message and short pigeonhole results. In `short_pigeonhole_provable` only the target size is restricted. Neither unrestricted target in Targets.lean has been proved. Keep the arithmetic proof and its original verification records intact.

Next, define the expanded-language counterpart of `Running` in SumRules.lean. Prove monotonicity of two such running sums by `Relativized.succ_induction`, then use `poly_correct` to obtain them for short bounded oracle entries. The old `Running.formula` requires arithmetic definability. Reusing that field for an arbitrary oracle would leave a gap. Reconstruction and the uniform averaging construction still need this calculus.

Local checks passed with the pinned Lean 4.36.0 toolchain. Incremental `lake build BoundedPrimes.Relativized.ShortPigeonhole --wfail` and the other module builds passed. `bash scripts/verify.sh --replay` accepted 1,566 axiom reports, including 77 new declarations, and replayed the export. `lake --no-build build --wfail` then reported all targets up to date. `lake env lean CI/MainAxioms.lean` followed by `python3 CI/check_axioms.py` on its output accepted all 14 principal results. The workflow's static scan also passed.

## Four squares

The [four-square application](BoundedPrimes/FourSquares/) is complete. Both first-order conclusions in Main.lean are in the CI audit. No proof obligation remains. The next review step is to check the bounded formula in `four_squares_bounded_idelta0` and compare the two cases of `Extra` in Slots.lean with the guide.

Incremental module builds with `--wfail`, `lake --no-build build --wfail`, `bash scripts/verify.sh --replay` and the CI audit (`lake env lean CI/MainAxioms.lean` followed by `python3 CI/check_axioms.py` on its output) passed. The [four-square verification excerpt](BoundedPrimes/FourSquares/verification.txt) includes the separate Nanoda check of the export from BoundedPrimes.FourSquares.Main. The original revision 15 logs are unchanged.

## Reuse the cache

Preserve the local build and dependencies. Use normal incremental builds and do not clean or recompile unchanged modules. If an environment reset removed build outputs, restore the pinned dependencies and the included project cache. On a matching Linux x86-64 toolchain, `bash scripts/setup.sh` handles both. If the dependencies are already present but the local build directory is absent, use `bash scripts/restore-cache.sh` and check with `lake --no-build build --wfail`. This check never compiles a stale target. Use `lake build BoundedPrimes.Name --wfail` for one new or changed module. Add finished modules to BoundedPrimes.lean and named milestones to Audit.lean. Run `bash scripts/verify.sh --replay` at the release milestone.

## Verification performed

Changed modules passed `lake build BoundedPrimes.Name --wfail`. The final `bash scripts/verify.sh --replay` performed an incremental build, the axiom audit and kernel replay. A separate directory sharing pinned dependency packages passed `bash scripts/restore-cache.sh`, `lake --no-build build --wfail` and a second restore preserving the build. The exported endpoints were also checked with Nanoda. See verification.txt and the certificate directory.

## Remaining review

No theorem in the main proof is left as a proof obligation. An independent reviewer can compare the expanded arithmetic formula and proof relation with the intended problem, then check the source in a fresh directory without the prebuilt project cache. No clean dependency build was run here. The optional nested bubblewrap check was unavailable in the container. The installed lean4lean executable reported incompatible object headers, so it supplied no check. Lean kernel replay and the separate Nanoda type check used the portable export format.
