# Working on BoundedPrimes

Read README.md and the relevant sections of paper/idelta0-primes-simplified.md. The paper is a proposed proof. Report mathematical gaps instead of assuming them. Keep this project anonymous. Do not publish, push, install paid services or use API keys without explicit instructions.

## Verification

* Keep the definitions of Target, AllModels and unboundedPrimes fixed. A change to the meaning of the target requires explicit review.
* Work in arbitrary models of Foundation's 𝗜𝚺₀. Model elements, their bounds and induction lengths can be nonstandard. Use ISigma0.succ_induction or the bounded least-number principle with a proof of definability. Do not add total exponentiation or a stronger induction theory to the assumptions.
* Do not use sorry, admit, new axioms, unsafe declarations or native_decide to discharge proof obligations. Keep conditional results explicitly conditional.
* Use the pinned dependencies. Do not edit files in .lake. The local Foundation source is under .lake/packages/Foundation/Foundation/FirstOrder/Arithmetic.
* Import each completed module in BoundedPrimes.lean. Add a line of the form `#print axioms shortName` in Audit.lean for each new milestone theorem under FFL.FirstOrder.Arithmetic.BoundedPrimes. Run `bash scripts/verify.sh --replay`. Check the printed statement as well as the axiom list.
* Leave a short status note in HANDOFF.md with the next concrete lemma, any gaps, and commands actually run. Do not replace the original pilot-check.txt with a claim about a different build.
