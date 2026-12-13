import BoundedPrimes.UniformCounting

/-! Nonnegative integer trees with the grid and the precision absorbed into the values. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


structure MeanTree (n N E : V) (f : V → V) (r : V → V → V) : Prop where
  graph : DefinableBoundedFunction₂ r
  leaf : ∀ y < N, r 0 y = f y
  upper : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    2*r (j+1) y ≤ r j l + r j h + 2*E
  lower : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    r j l + r j h ≤ 2*r (j+1) y + 2*E

theorem Estimates.mean_tree (h : Estimates A n N D W r) :
    MeanTree n N D (fun y => W*D*truthBit (A y)) (fun j y => W*r j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  refine ⟨by definability,?_,?_,?_⟩
  · intro y hy
    rw [h.leaves y hy,mul_assoc]
  · intro j hj y hy l hl u hu lo hi
    exact le_of_not_gt fun e => h.step j hj y hy l hl u hu lo hi (.inl e)
  · intro j hj y hy l hl u hu lo hi
    exact le_of_not_gt fun e => h.step j hj y hy l hl u hu lo hi (.inr e)

lemma constant_tree (n N a : V) : MeanTree n N 0 (fun _ => a) (fun _ _ => a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact ⟨by definability,fun _ _ => rfl,by simp [two_mul],by simp [two_mul]⟩

theorem MeanTree.scale (h : MeanTree n N E f r) (a : V) :
    MeanTree n N (a*E) (fun y => a*f y) (fun j y => a*r j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  refine ⟨by definability,fun y hy => congrArg (a*·) (h.leaf y hy),?_,?_⟩
  · intro j hj y hy l hl u hu lo hi
    simpa only [mul_add,mul_left_comm a 2] using
      (Arithmetic.mul_le_mul_left (h.upper j hj y hy l hl u hu lo hi) :
        a*(2*r (j+1) y) ≤ a*(r j l+r j u+2*E))
  · intro j hj y hy l hl u hu lo hi
    simpa only [mul_add,mul_left_comm a 2] using
      (Arithmetic.mul_le_mul_left (h.lower j hj y hy l hl u hu lo hi) :
        a*(r j l+r j u) ≤ a*(2*r (j+1) y+2*E))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
