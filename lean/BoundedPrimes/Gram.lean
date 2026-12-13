import BoundedPrimes.ShortMass

/-! Expand products of row sums into sums of column inner products by two bounded interchanges. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


lemma matrix_weight {Q : V → V → V} (dq : DefinableBoundedFunction₂ Q)
    (df : DefinableBoundedFunction₁ f) :
    DefinableBoundedFunction₂ (fun i j => Q i j * f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  have := df.1
  have := df.2
  definability

theorem Brief.gram (l : Brief m) (r : Brief n) {U W : V → V → V}
    (du : DefinableBoundedFunction₂ U) (dw : DefinableBoundedFunction₂ W) :
    total m (fun i => total n (U i) * total n (W i)) =
      total n (fun j => total n (fun k => total m (fun i => U i j * W i k))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have := dw.1
  have := dw.2
  have rowU (i : V) : DefinableBoundedFunction₁ (fun j => U i j) := by definability
  have rowW (i : V) : DefinableBoundedFunction₁ (fun j => W i j) := by definability
  apply Eq.trans _ ((l.swap r (matrix_weight du (r.family dw))).trans _)
  · exact congrArg (total m) (funext fun i => (r.right_times (rowU i) _).symm)
  apply congrArg (total n)
  funext j
  have key : DefinableBoundedFunction₂ (fun i k => U i j * W i k) := by definability
  exact Eq.trans (congrArg (total m) (funext fun i => (r.times (rowW i) (U i j)).symm))
    (l.swap r key)

theorem Brief.gram_def (l : Brief m) {U W : V → V → V}
    (du : DefinableBoundedFunction₂ U) (dw : DefinableBoundedFunction₂ W) :
    DefinableBoundedFunction₂ (fun j k => total m (fun i => U i j * W i k)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have := dw.1
  have := dw.2
  exact l.family₂ (q := fun j k i => U i j * W i k) (by definability)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
