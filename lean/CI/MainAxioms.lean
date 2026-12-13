import BoundedPrimes

/-!
CI audit of the principal conclusions.

The statements are printed so the log shows exactly what was proved.
`CI/check_axioms.py` then fails the job unless every listed theorem depends
only on Lean's standard axioms (propext, Classical.choice, Quot.sound).
In particular any use of `sorry` would appear as `sorryAx` and fail the check.
-/

open FFL.FirstOrder.Arithmetic.BoundedPrimes

-- Definitions the main statements refer to
#print unboundedPrimes
#print Target
#print pigeonFormula
#print primeBoundFormula

-- Statements
#check @unbounded_primes_idelta0
#check @primes_expanded
#check @prime_bound_idelta0
#check @pigeon_idelta0
#check @double_pigeonhole_idelta0
#check @primes_target
#check @four_squares_bounded_idelta0
#check @four_squares_idelta0

-- Axiom audit
#print axioms unbounded_primes_idelta0
#print axioms primes_expanded
#print axioms prime_bound_idelta0
#print axioms pigeon_idelta0
#print axioms double_pigeonhole_idelta0
#print axioms primes_target
#print axioms four_squares_bounded_idelta0
#print axioms four_squares_idelta0
