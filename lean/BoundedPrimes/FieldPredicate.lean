import BoundedPrimes.WordLaws

/-! Bounded induction can use all of the field equations at once. The
cardinality p remains a free variable in the operation graphs. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def FieldInvariant (k Q A L p : V) : Prop :=
  WordEquations p (fieldAdd p) (fieldMul k Q A L p)

set_option maxHeartbeats 1500000 in
instance field_invariant_defined (k Q A L : V) :
    𝚺ᴬ₀.DefinablePred (FieldInvariant k Q A L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FieldInvariant WordEquations
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
