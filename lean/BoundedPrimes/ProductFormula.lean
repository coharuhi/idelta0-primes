import BoundedPrimes.ProductRule

/-! Bounded definability of the verifier. Each local check is a fixed formula.
The parameters k,Q encode the width and radix of a record, and A bounds the pool. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Gate (k Q l c q r : V) : Prop :=
  Subproducts (InPool k Q l c) q (π₂ (π₁ r)) (π₁ (π₂ r)) (π₂ (π₂ r))

def Reason (k Q l c r : V) : Prop := productRule (InPool k Q l c) r

def CheckProduct (k Q A n r : V) : Prop := Certified productRule k Q A n r

set_option maxHeartbeats 1500000 in
instance gate_defined (k Q : V) : 𝚺ᴬ₀.DefinableRel₄ (Gate k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Gate Subproducts claimWord recombine
  definability

instance reason_defined (k Q : V) : 𝚺ᴬ₀.DefinableRel₃ (Reason k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴬ₀.DefinableRel₃ (fun l c r =>
    ((π₁ (π₁ r) = 2 ∧ π₂ (π₂ r) = π₂ (π₁ r) * π₁ (π₂ r)) ∨
    ∃ q ≤ π₁ (π₁ r), 1 < q ∧ q*q = π₁ (π₁ r) ∧ Gate k Q l c q r))
  definability

instance check_product_defined (k Q A : V) : 𝚺ᴬ₀.DefinableRel (CheckProduct k Q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴬ₀.DefinableRel (fun n v => ∃ l ≤ n, ∃ c < A,
    (∀ i < l, Reason k Q l c (slot k Q c i)) ∧ InPool k Q l c v)
  definability

def ProductAt (k Q A n p x y z : V) : Prop := CheckProduct k Q A n (claimWord p x y z)

instance product_at_defined (k Q A n : V) : 𝚺ᴬ₀.DefinableRel₄ (ProductAt k Q A n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ProductAt claimWord
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
