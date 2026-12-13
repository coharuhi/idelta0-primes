import BoundedPrimes.FieldCoordinates

/-! The bottom of the tower. All equations here are on words of length one. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q A L a b : V}

lemma is_bit (h : a < 2) : a = 0 ∨ a = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_succ_iff_le.mp (by rwa [one_add_one_eq_two]))

lemma add_bit (ha : a < 2) (hb : b < 2) :
    fieldAdd (2 : V) a b = 1 ↔ a ≠ b := by
  obtain ⟨le, bits⟩ := field_add_spec Exponential.exponential_one_two ha b
  simpa only [digit_low, mod_eq_self_of_lt le, mod_eq_self_of_lt ha,
    mod_eq_self_of_lt hb] using bits 0 zero_lt_one

lemma equal_bits_add (ha : a < 2) : fieldAdd (2 : V) a a = 0 :=
  (is_bit (field_add_spec Exponential.exponential_one_two ha a).1).resolve_right
    (fun h => (add_bit ha ha).mp h rfl)

theorem base_equations (h : HasProducts k Q A L 2) :
    WordEquations 2 (fieldAdd 2) (fieldMul k Q A L 2) := by
  have a₀ := equal_bits_add (V := V) zero_lt_two
  have a₁ := equal_bits_add (V := V) one_lt_two
  have l := (add_bit (V := V) zero_lt_two one_lt_two).mpr zero_ne_one
  have r := (add_bit (V := V) one_lt_two zero_lt_two).mpr one_ne_zero
  have m₀ := product_base h zero_lt_two zero_lt_two
  have m₁ := product_base h one_lt_two one_lt_two
  have s := product_base h zero_lt_two one_lt_two
  have t := product_base h one_lt_two zero_lt_two
  refine ⟨?_, fun _ ha => equal_bits_add ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rcases is_bit ha with rfl | rfl <;> assumption
  · intro a ha b hb
    rcases is_bit ha with rfl | rfl <;> rcases is_bit hb with rfl | rfl <;>
      simp only [a₀, a₁, l, r]
  · intro a ha b hb c hc
    rcases is_bit ha with rfl | rfl <;> rcases is_bit hb with rfl | rfl <;>
      rcases is_bit hc with rfl | rfl <;> simp only [a₀, a₁, l, r]
  · intro a ha; rw [product_base h ha zero_lt_two, mul_zero]
  · intro a ha; rw [product_base h ha one_lt_two, mul_one]
  · intro a ha b hb; rw [product_base h ha hb, product_base h hb ha, mul_comm]
  · intro a ha b hb c hc
    rw [product_base h ha hb, product_base h (one_bit_product ha hb) hc,
      product_base h hb hc, product_base h ha (one_bit_product hb hc), mul_assoc]
  · intro a ha b hb c hc
    rcases is_bit ha with rfl | rfl <;> rcases is_bit hb with rfl | rfl <;>
      rcases is_bit hc with rfl | rfl <;> simp only [a₀, a₁, l, r, m₀, m₁, s, t, mul_zero, mul_one]
  · intro a ha ne
    rw [(is_bit ha).resolve_left ne]
    exact ⟨1, one_lt_two, m₁.trans (mul_one _)⟩
  · intro a ha
    rcases is_bit ha with rfl | rfl <;> simp [m₀, m₁, a₀, a₁]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
