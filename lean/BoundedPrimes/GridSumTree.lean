import BoundedPrimes.OrthogonalError

/-! Sum a family of grid estimates on the whole parameter interval or along a definable selection. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {P Q : V → V → V} {U T : V → V → V → V}


lemma tree_select {m : V} (h : GridFamily P m n N b D W U)
    (df : DefinableBoundedFunction₁ f) (sel : ∀ i < k, f i < m) :
    GridFamily (fun i y => P (f i) y) k n N b D W (fun i j y => U (f i) j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have := df.1
  have := df.2
  exact ⟨by definability,fun i hi => h.2 _ (sel i hi)⟩

theorem grid_sum (l : Brief k) (dp : DefinableBoundedFunction₂ P)
    (h : GridFamily P k n N b D W U) :
    let r := fun j y => total k (fun i => U i j y)
    MeanTree n N (k*(b*D)) (fun y => W*D*vectorSum k P y) r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : DefinableBoundedFunction₁ (fun _ : V => b*D) := by definability
  have a := l.mean_sum (v := fun i y => W*D*P i y) h.1 de (fun i hi => (h.2 i hi).1)
  rw [(sum_constant k (b*D)).total_eq] at a
  refine ⟨⟨a.graph,?_,a.upper,a.lower⟩,?_⟩
  · intro y hy
    exact (a.leaf y hy).trans (l.times (matrix_row (matrix_flip dp) y) (W*D))
  · intro j hj y hy z hz e
    apply l.identify (family_column h.1 j z)
    exact fun i hi => ((h.2 i hi).2.1 j hj _ hy _ hz e).symm

noncomputable def diagonalSum (k : V) (P : V → V → V) (y : V) :=
  total k (fun j => P (j+k*j) y)

theorem grid_diag (l : Brief k) (dp : DefinableBoundedFunction₂ P)
    (h : GridFamily P (k*k) n N b D W U) :
    let r := fun j y => total k (fun i => U (i+k*i) j y)
    MeanTree n N (k*(b*D)) (fun y => W*D*diagonalSum k P y) r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have df : DefinableBoundedFunction₁ (fun i => i+k*i) := by definability
  have dq : DefinableBoundedFunction₂ (fun i y => P (i+k*i) y) := by definability
  exact grid_sum l dq (tree_select h df (fun i hi => pack_lt hi hi))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
