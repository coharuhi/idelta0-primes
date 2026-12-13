# Review the bounded-primes project

Revision 15 closes the original target. Read §10 of the paper and [STATEMENTS.md](STATEMENTS.md). The final theorems are in UnboundedPrimes.lean, PrimeStatements.lean and PigeonSchema.lean. Preserve the definitions of unboundedPrimes, Target and AllModels.

## Reuse the cache

Preserve the local build and dependencies. Use normal incremental builds and do not clean or recompile unchanged modules. If an environment reset removed build outputs, restore the pinned dependencies and the included project cache. On a matching Linux x86-64 toolchain, `bash scripts/setup.sh` handles both. If the dependencies are already present but the local build directory is absent, use `bash scripts/restore-cache.sh` and check with `lake --no-build build --wfail`. This check never compiles a stale target. Use `lake build BoundedPrimes.Name --wfail` for one new or changed module. Add finished modules to BoundedPrimes.lean and named milestones to Audit.lean. Run `bash scripts/verify.sh --replay` at the release milestone.

## Verification performed

Changed modules passed `lake build BoundedPrimes.Name --wfail`. The final `bash scripts/verify.sh --replay` performed an incremental build, the axiom audit and kernel replay. A separate directory sharing pinned dependency packages passed `bash scripts/restore-cache.sh`, `lake --no-build build --wfail` and a second restore preserving the build. The exported endpoints were also checked with Nanoda. See verification.txt and the certificate directory.

## Remaining review

No theorem in the main proof is left as a proof obligation. An independent reviewer can compare the expanded arithmetic formula and proof relation with the intended problem, then check the source in a fresh directory without the prebuilt project cache. No clean dependency build was run here. The optional nested bubblewrap check was unavailable in the container. The installed lean4lean executable reported incompatible object headers, so it supplied no check. Lean kernel replay and the separate Nanoda type check used the portable export format.
