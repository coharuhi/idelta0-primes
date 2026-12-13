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

-- Relativized language and first-order schemas.
#print Relativized.theory
#print Relativized.scheme
#print Relativized.shortPigeonhole
#check @Relativized.update_provable
#print axioms Relativized.update_provable
#check @Relativized.message_provable
#print axioms Relativized.message_provable
#check @Relativized.iteration_provable
#print axioms Relativized.iteration_provable
#check @Relativized.comprehension_provable
#print axioms Relativized.comprehension_provable
#check @Relativized.poly_provable
#print axioms Relativized.poly_provable
#check @Relativized.short_pigeonhole_provable
#print axioms Relativized.short_pigeonhole_provable

-- Unrestricted relativized WPHP and arithmetic recovery.
#print Relativized.doubling
#print Relativized.quantitative
#check @Relativized.Proof.iff_defined
#print axioms Relativized.Proof.iff_defined
#check @Relativized.oracle_bound
#print axioms Relativized.oracle_bound
#check @Relativized.oracle_collision
#print axioms Relativized.oracle_collision
#check @Relativized.doubling_provable
#print axioms Relativized.doubling_provable
#check @Relativized.quantitative_provable
#print axioms Relativized.quantitative_provable
#check @Relativized.recovered_pigeon_idelta0
#print axioms Relativized.recovered_pigeon_idelta0
#check @Relativized.recovered_double_pigeonhole_idelta0
#print axioms Relativized.recovered_double_pigeonhole_idelta0
#check @Relativized.recovered_weak_pigeonhole
#print axioms Relativized.recovered_weak_pigeonhole

-- Regression checks for specialization and the resulting arithmetic theorems.
open Lean Meta

private def binders : Expr → List BinderInfo
  | .forallE _ _ body info => info :: binders body
  | _ => []

-- Compare the actual Lean types, including binder order and implicit arguments.
run_meta do
  for (old, new) in [
      (``pigeon_idelta0, ``Relativized.pigeon_schema_of_quantitative),
      (``double_pigeonhole_idelta0, ``Relativized.double_pigeonhole_idelta0_of_doubling)] do
    let before := (← getConstInfo old).type
    let after := (← getConstInfo new).type
    unless after.isForall && !after.bindingBody!.hasLooseBVars do
      throwError m!"The conclusion depends on the proof argument for {new}"
    unless binders before == binders after.bindingBody! do
      throwError m!"Different binder annotations for {old} and {new}"
    unless ← isDefEq before after.bindingBody! do
      throwError m!"Different types for {old} and {new}"
    logInfo m!"Same Lean type after the leading hypothesis for {old}"

-- Unconditional recovery must preserve all three original signatures.
run_meta do
  for (old, new) in [
      (``pigeon_idelta0, ``Relativized.recovered_pigeon_idelta0),
      (``double_pigeonhole_idelta0, ``Relativized.recovered_double_pigeonhole_idelta0),
      (``weak_pigeonhole, ``Relativized.recovered_weak_pigeonhole)] do
    let before := (← getConstInfo old).type
    let after := (← getConstInfo new).type
    unless binders before == binders after do
      throwError m!"Different binder annotations for {old} and {new}"
    unless ← isDefEq before after do
      throwError m!"Different types for {old} and {new}"
    logInfo m!"Same unconditional Lean type for {old} and {new}"

-- The old module supplies syntax and semantics. Check the transitive proof
-- dependencies, bypassing cached lists of axioms so the old proofs would show up.
run_meta do
  let roots := [``Relativized.doubling_provable, ``Relativized.quantitative_provable,
    ``Relativized.recovered_pigeon_idelta0, ``Relativized.recovered_double_pigeonhole_idelta0,
    ``Relativized.recovered_weak_pigeonhole, ``Relativized.pigeon_schema_of_quantitative,
    ``Relativized.double_pigeonhole_idelta0_of_doubling,
    ``Relativized.weak_pigeonhole_of_quantitative, ``Relativized.doubling_of_quantitative_one]
  let env := (← getEnv).checked.get
  let mut seen : NameSet := {}
  let mut pending := roots.toArray
  while !pending.isEmpty do
    let c := pending.back!
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError m!"Missing kernel entry for {c}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains c do
        throwError m!"Unexpected axiom {c}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  for required in [``pigeonSentence, ``doublePigeon, ``Relativized.scheme_of_definable,
      ``Relativized.query_defined, ``Relativized.Proof.uniform_counting,
      ``Relativized.Proof.weak_pigeonhole, ``Relativized.doubling, ``Relativized.quantitative] do
    unless seen.contains required do
      throwError m!"Dependency check could not find {required}"
  for old in [``pigeon_idelta0, ``double_pigeonhole_idelta0, ``pigeon_provable,
      ``relational_weak_pigeonhole, ``weak_pigeonhole, ``no_nine_into_eight] do
    if seen.contains old then
      throwError m!"Transfer depends on the old proof of {old}"
  logInfo "The transfers use the original sentences and are independent of the old WPHP proofs."
