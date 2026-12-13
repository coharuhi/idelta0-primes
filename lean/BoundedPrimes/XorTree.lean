import BoundedPrimes.XorForce

/-! XOR pullback of a tree and pointwise addition of two trees with their separate error allowances. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


theorem MeanTree.translate (h : MeanTree n N E f r) (hn : Exponential n N) (a : V) :
    MeanTree n N E (fun y => f (xorWord n N y a)) (fun j y => r j (xorWord n N y a)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  refine ⟨?_,fun _ hy => h.leaf _ (xor_bits hn hy a).1,?_,?_⟩
  · unfold xorWord
    definability
  · intro j hj y hy l hl u hu lo hi
    have e := h.upper j hj _ (xor_bits hn hy a).1
    rcases xor_pair hn hy hl hu lo hi a with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact e _ (xor_bits hn hl a).1 _ (xor_bits hn hu a).1 e₀ e₁
    · rw [add_comm (r j _) (r j _)]
      exact e _ (xor_bits hn hu a).1 _ (xor_bits hn hl a).1 e₁ e₀
  · intro j hj y hy l hl u hu lo hi
    have e := h.lower j hj _ (xor_bits hn hy a).1
    rcases xor_pair hn hy hl hu lo hi a with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact e _ (xor_bits hn hl a).1 _ (xor_bits hn hu a).1 e₀ e₁
    · rw [add_comm (r j _) (r j _)]
      exact e _ (xor_bits hn hu a).1 _ (xor_bits hn hl a).1 e₁ e₀

theorem MeanTree.add (h : MeanTree n N E f r) (k : MeanTree n N F g s) :
    MeanTree n N (E+F) (fun y => f y+g y) (fun j y => r j y+s j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := k.graph.1
  have := k.graph.2
  refine ⟨by definability,fun y hy => congrArg₂ (·+·) (h.leaf y hy) (k.leaf y hy),?_,?_⟩
  · intro j hj y hy l hl u hu lo hi
    rw [mul_add,mul_add 2 E]
    exact (add_le_add (h.upper j hj y hy l hl u hu lo hi)
      (k.upper j hj y hy l hl u hu lo hi)).trans_eq (by ac_rfl)
  · intro j hj y hy l hl u hu lo hi
    rw [mul_add,mul_add 2 E]
    apply le_trans (le_of_eq _) ((add_le_add (h.lower j hj y hy l hl u hu lo hi)
      (k.lower j hj y hy l hl u hu lo hi)).trans_eq (by ac_rfl))
    ac_rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes
