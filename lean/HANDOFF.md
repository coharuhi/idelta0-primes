# Review of the unified proof

Revision 16 uses the expanded-language proof for both arithmetic WPHP schemas and both number-theory applications. Read §§6.4, 9.4 and 10 of the [paper](../idelta0-primes-proof.md) and the [formal statements](STATEMENTS.md). Preserve the definitions in [Target](BoundedPrimes/Target.lean), [PigeonStatements](BoundedPrimes/PigeonStatements.lean) and [Targets](BoundedPrimes/Relativized/Targets.lean).

The [combined record](verification.txt) includes the results from `bash scripts/verify.sh --replay`, `lake --no-build build --wfail`, `lake env lean CI/MainAxioms.lean`, `python3 CI/check_axioms.py` on its output, and `bash scripts/check-certificate.sh` with Nanoda and with Lean. The local audit accepts 1,556 declarations. The principal CI audit covers 25 declarations and checks the dependency paths. Nanoda accepted the ten exported conclusions and their dependencies, 16,242 declarations in total.

There is no outstanding lemma for either WPHP target. The next review should check the arithmetic interpretation of expanded induction, the two generator substitutions and the use of the translation theorem in §11. The latter is external to Lean. No explicit first-order derivation tree or Frege proof generator has been extracted. Earlier numbered verification logs and the pilot record are historical.
