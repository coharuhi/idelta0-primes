import BoundedPrimes.Word

/-! Two bounded choice operations for vector computations. The choices
are made by packing slots from definable relations. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P : V}

theorem slot_pair {R : V → V → V → Prop} [𝚺ᴬ₀.DefinableRel₃ R]
    (hp : Exponential w p) (hP : Exponential (w*m) P)
    (total : ∀ i < m, ∃ a < p, ∃ b < p, R i a b) :
    ∃ a < P, ∃ b < P, ∀ i < m, R i (slot w p a i) (slot w p b i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i a => ∃ b < p, R i a b
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  obtain ⟨a, ha, hit⟩ := slot_pack (F := G) hp hP total
  let J := fun i b => R i (slot w p a i) b
  have dj : 𝚺ᴬ₀.DefinableRel J := by unfold J; definability
  obtain ⟨b, hb, both⟩ := slot_pack (F := J) hp hP hit
  exact ⟨a, ha, b, hb, both⟩

theorem pair_unique {R : V → V → Prop}
    (h : ∃ a < P, ∃ b < P, R a b ∧ ∀ u < P, ∀ v < P, R u v → u = a ∧ v = b) :
    ∃! q, q < P*P ∧ R (q%P) (q/P) := by
  obtain ⟨a, ha, b, hb, e, un⟩ := h
  have pos := lt_of_le_of_lt (Arithmetic.zero_le _) ha
  refine ⟨a+P*b, ⟨pack_lt ha hb, ?_⟩, ?_⟩
  · rw [add_comm, div_mul_add' _ _ ha, mul_comm P, mod_mul_add_of_lt _ _ ha]
    exact e
  · rintro q ⟨hq, eq⟩
    obtain ⟨rfl, rfl⟩ := un _ (mod_lt q pos) _ (div_lt_of_lt_mul hq) eq
    rw [add_comm, div_add_mod]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
