# Review of the unified proof

29 December 2026. Section references below point to the archived paper. The standalone [primitive checker](../primitive/README.md) replays the full doubling proof. This documentation change leaves the Lean statements and proofs unchanged. The new one-shear argument is separate.

Revision 16 uses the expanded-language proof for both arithmetic WPHP schemas and both number-theory applications. Read §§6.4, 9.4 and 10 of the [paper](../revision-17/idelta0-primes-proof.md) and the [formal statements](STATEMENTS.md). Preserve the definitions in [Target](BoundedPrimes/Target.lean), [PigeonStatements](BoundedPrimes/PigeonStatements.lean) and [Targets](BoundedPrimes/Relativized/Targets.lean).

The [combined record](verification.txt) includes the results from `bash scripts/verify.sh --replay`, `lake --no-build build --wfail`, `lake env lean CI/MainAxioms.lean`, `python3 CI/check_axioms.py` on its output, and `bash scripts/check-certificate.sh` with Nanoda and with Lean. That audit covered 1,556 declarations. The principal CI audit covers 25 declarations and checks the dependency paths. Nanoda accepted the ten exported conclusions and their dependencies, 16,242 declarations in total.

There is no outstanding lemma for either WPHP target. The next review should check the arithmetic interpretation of expanded induction, the two generator substitutions and the use of the translation theorem in §11. The latter is external to Lean. No explicit first-order derivation tree or Frege proof generator has been extracted. Earlier numbered verification logs and the pilot record are historical.

## LK summation schemas

The separate [LKSum development](BoundedPrimes/LK/Provability.lean) proves boundedness and first-order provability for all external depths, including 17 and 42, in both languages. From `lk/` we ran `python3 prove.py rules --emit` and `python3 verify.py targets`. From `lean/` we ran `bash scripts/verify.sh --replay` (1,573 audited declarations), `lake --no-build build --wfail` and `python3 -B scripts/check-lk-schemas.py`. The latter compares sample expansions and checks the composition equations. The previous Nanoda run covered the original targets only.

The next lemma for a verified primitive expansion would be preservation of a primitive derivation under capture-avoiding replacement of a predicate by a bounded formula, including the identity, equality and induction cases. The [elimination argument](../lk/admissibility.md) is external to Lean. Neither the checker nor an expanded inference count is certified here.
