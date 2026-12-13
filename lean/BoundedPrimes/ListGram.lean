import BoundedPrimes.ListScalar

/-! Trace identity for the two signs. The diagonal counts repeated choices as well as a column paired with itself. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}


lemma matrix_row (du : DefinableBoundedFunction₂ U) (i : V) :
    DefinableBoundedFunction₁ (U i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  exact show DefinableBoundedFunction₁ (fun j => U i j) by definability

lemma matrix_flip (du : DefinableBoundedFunction₂ U) :
    DefinableBoundedFunction₂ (fun j i => U i j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

lemma square_function {f : V → V} (df : DefinableBoundedFunction₁ f) :
    DefinableBoundedFunction₁ (fun i => f i*f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  definability

noncomputable def innerSum (m : V) (U : V → V → V) (j k : V) :=
  total m (fun i => U i j * U i k)

noncomputable def squareMass (m n : V) (U : V → V → V) :=
  total m (fun i => total n (U i)*total n (U i))

theorem Brief.inner_rows (l : Brief m) (r : Brief n) (du : DefinableBoundedFunction₂ U) :
    Sums n (fun j => total n (innerSum m U j)) (squareMass m n U) := by
  unfold squareMass
  rw [l.gram r du du]
  exact r.tot (r.family (l.gram_def du du))

theorem Brief.inner_bound (l : Brief m) (r : Brief n)
    (du : DefinableBoundedFunction₂ U) (dw : DefinableBoundedFunction₂ W)
    (active : CountOf n L N)
    (cap : ∀ j < n, 2*(total n (innerSum m U j) + total n (innerSum m W j)) ≤
      (N*(m+p*h)+m*h)*truthBit (L j)) :
    2*(squareMass m n U+squareMass m n W) ≤ N*(N*(m+p*h)+m*h) := by
  rw [mul_comm N (N*(m+p*h)+m*h)]
  exact (((l.inner_rows r du).add (l.inner_rows r dw)).scale 2).mono
    (Sums.scale active _) cap

end FFL.FirstOrder.Arithmetic.BoundedPrimes
