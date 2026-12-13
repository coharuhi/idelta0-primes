import BoundedPrimes.WordField

/-! Use the bottom bit of a field product as a binary character. This choice
lets the multiplier itself supply the change of variables for orthogonality. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p u u' v x y : V}

namespace WordField

variable (F : WordField p)

theorem solve_mul (hx : x < p) (ne : x ≠ 0) (hy : y < p) :
    ∃! v, v < p ∧ F.mul x v = y := by
  let X : FieldWord p := ⟨x, hx⟩
  let Y : FieldWord p := ⟨y, hy⟩
  obtain ⟨r, hr⟩ := F.algebra.inverse X (fun e => ne (congrArg Subtype.val e))
  let v := F.closed.times r Y
  have e : F.closed.times X v = Y := by
    unfold v
    rw [← F.algebra.assocM, hr, F.algebra.mc, F.algebra.mi]
  have ok : F.mul x v = y := congrArg Subtype.val e
  exact ⟨_, ⟨v.2, ok⟩, fun _ h => F.cancel hx h.1 v.2 ne (h.2.trans ok.symm)⟩

noncomputable def charBit (u v : V) := digit 0 (F.mul u v)

theorem char_defined : DefinableBoundedFunction₂ F.charBit := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold charBit
  definability

instance char_bounded : Bounded₂ F.charBit := F.char_defined.1
instance char_formula : 𝚺ᴬ₀.DefinableFunction₂ F.charBit := F.char_defined.2

lemma char_linear (hu : u < p) (hu' : u' < p) (hv : v < p) :
    F.charBit (fieldAdd p u u') v = 1 ↔ F.charBit u v ≠ F.charBit u' v := by
  have hp := exponential_of_pow2 F.pow
  have pos : 0 < log p := lt_of_not_ge fun h => by
    rw [le_antisymm h (Arithmetic.zero_le _)] at hp
    exact F.closed.size.ne (Exponential.uniq (by simp : Exponential (0 : V) 1) hp)
  have e : F.mul (fieldAdd p u u') v = fieldAdd p (F.mul u v) (F.mul u' v) :=
    congrArg Subtype.val (F.algebra.dist' ⟨u,hu⟩ ⟨u',hu'⟩ ⟨v,hv⟩)
  unfold charBit
  rw [e]
  exact (field_add_spec hp (F.closed.mul_lt _ hu _ hv) _).2 0 pos

lemma char_equal (hu : u < p) (hu' : u' < p) (hv : v < p) :
    F.charBit u v = F.charBit u' v ↔ F.mul (fieldAdd p u u') v % 2 = 0 := by
  have e := F.char_linear hu hu' hv
  unfold charBit at *
  rw [digit_eq (by simp : Exponential (0 : V) 1), div_one] at e
  have small : F.mul (fieldAdd p u u') v % 2 ≤ 1 := by
    apply lt_succ_iff_le.mp
    rw [one_add_one_eq_two]
    exact mod_lt _ zero_lt_two
  rcases le_one_iff_eq_zero_or_one.mp small with z | z <;> simp [z] at e ⊢ <;> exact e

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
