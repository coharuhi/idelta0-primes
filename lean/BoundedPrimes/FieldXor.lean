import BoundedPrimes.Overlap

/-! Field addition on a power-of-two interval, including its decomposition
into the two coordinates of a quadratic extension. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p k i x y : V}

noncomputable def fieldAdd (p x y : V) := xorWord (log p) p x y

theorem field_add_defined : DefinableBoundedFunction₃ (fieldAdd : V → V → V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₄ (fun z p x y : V => XorSpec (log p) (p+x) y z) := by
    unfold XorSpec
    definability
  have cap : DefinableBoundedFunction₃ (fun p x (_ : V) => level (p+x)) := by definability
  obtain ⟨b, hb⟩ := cap.1
  exact ⟨⟨b, fun v => (xor_spec _ _ _).1.le.trans (hb v)⟩,
    d.of_iff (fun _ => xor_graph _ _ _ _)⟩

instance field_add_bounded : Bounded₃ (fieldAdd : V → V → V → V) :=
  field_add_defined.1

instance field_add_definable : 𝚺ᴬ₀.DefinableFunction₃ (fieldAdd : V → V → V → V) :=
  field_add_defined.2

theorem field_add_spec (hp : Exponential k p) (hx : x < p) (y : V) :
    fieldAdd p x y < p ∧ ∀ i < k, (digit i (fieldAdd p x y) = 1 ↔ digit i x ≠ digit i y) := by
  rw [fieldAdd, hp.log_eq_of_exp]
  exact xor_bits hp hx y

lemma digit_mod_field (hp : Exponential k p) (hi : i < k) (x : V) :
    digit i (x%p) = digit i x := by
  obtain ⟨u, ⟨_, hu⟩, _⟩ := power_initial_segment hp hi.le
  have dvd := hu.succ.range_pow2.dvd_of_le hp.range_pow2
    (hu.succ.monotone_le hp (succ_le_iff_lt.mpr hi))
  apply digit_same
  rw [digit_eq hu, digit_eq hu, ← LenBit.iff_rem, ← LenBit.iff_rem, LenBit.mod dvd]

lemma digit_div_field (hp : Exponential k p) (hi : i < k) (x : V) :
    digit i (x/p) = digit (k+i) x := by
  obtain ⟨u, ⟨_, hu⟩, _⟩ := power_initial_segment hp hi.le
  rw [digit_eq hu, digit_eq (hp.add_mul hu), Arithmetic.div_mul]

theorem field_add_coords (hp : Exponential k p) (hx : x < p*p) (y : V) :
    fieldAdd (p*p) x y % p = fieldAdd p (x%p) (y%p) ∧
    fieldAdd (p*p) x y / p = fieldAdd p (x/p) (y/p) := by
  obtain ⟨lt, bits⟩ := field_add_spec (hp.add_mul hp) hx y
  have lo := field_add_spec hp (mod_lt x hp.range_pos) (y%p)
  have hi := field_add_spec hp (show x/p < p from div_lt_of_lt_mul hx) (y/p)
  constructor
  · apply word_ext hp (mod_lt _ hp.range_pos) lo.1
    intro i l
    rw [digit_mod_field hp l, bits _ (lt_of_lt_of_le l le_self_add), lo.2 _ l,
      digit_mod_field hp l, digit_mod_field hp l]
  · apply word_ext hp (div_lt_of_lt_mul lt) hi.1
    intro i l
    rw [digit_div_field hp l, bits _ (add_lt_add_right l _), hi.2 _ l,
      digit_div_field hp l, digit_div_field hp l]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
