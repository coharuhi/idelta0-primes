import BoundedPrimes.FieldSizes
import BoundedPrimes.MessageSizes

/-! The exact tenth-root grid from §5.1. The coefficient length is small
enough for short iteration with an entire vector as the state. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {H L b f s w : V}

def GridSide (H s : V) : Prop := 1 < s ∧ s ≤ H ∧ H ≤ s^10 ∧ (s-1)^10 < H

noncomputable def curveDegree (s : V) := 64*(s-1)

theorem grid_exists (high : 1 < H) : ∃ s, GridSide H s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun x : V => H ≤ x^10) := by
    have e (x : V) : x^10 = ((x*x)*(x*x)*x)*((x*x)*(x*x)*x) := by
      rw [show (10 : ℕ) = 5+5 from rfl, pow_add, pow_succ x 4, pow_four_eq_sq_sq, sq, sq]
    simp only [e]
    definability
  have test : H ≤ H^10 := by simpa using pow_le_pow_right₀ high.le (by decide : 1 ≤ 10)
  obtain ⟨s, hs, least⟩ := ISigma0.least_number d (x := H) test
  have gt : 1 < s := by
    by_contra! h
    exact high.not_ge (hs.trans (by simpa using pow_le_pow_left₀ (Arithmetic.zero_le _) h 10))
  have sub := sub_add_self_of_le gt.le
  exact ⟨s, gt, le_of_not_gt (fun e => least H e test), hs,
    lt_of_not_ge (least _ (succ_le_iff_lt.mp sub.le))⟩

lemma grid_capacity (grid : GridSide H s) (fit : (f+1)^2 < H) (size : b = H*f) :
    (b+1)*b < s^32 := by
  obtain ⟨hs, _, low, _⟩ := grid
  have high := lt_of_le_of_lt (one_le_pow₀ (show 1 ≤ f+1 from le_add_self)) fit
  have le : b+1 ≤ H*(f+1) := by
    rw [size, mul_add, mul_one]
    exact add_le_add_right high.le _
  calc
    _ ≤ (H*(f+1))^2 := by rw [sq]; exact times_le le (le_trans le_self_add le)
    _ = H^2*(f+1)^2 := mul_pow _ _ _
    _ < H^2*H := mul_lt_mul_of_pos_left fit (pow_pos (zero_lt_one.trans high) 2)
    _ = H^3 := (pow_succ H 2).symm
    _ ≤ (s^10)^3 := pow_le_pow_left₀ (Arithmetic.zero_le _) low 3
    _ ≤ s^32 := by rw [← pow_mul]; exact pow_le_pow_right₀ hs.le (by decide)

theorem grid_vector_bits (grid : GridSide H s) (base : 64 ≤ L) (poly : L^124 ≤ 2*H)
    (pw : Pow2 w) (width : w ≤ L^2) :
    1 ≤ w*(curveDegree s+1) ∧ (w*(curveDegree s+1))^3 ≤ H := by
  have pos := pos_iff_one_le.mp pw.pos
  have two : (2 : V) ≤ 64 := by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 64)
  have vs : 1 ≤ s-1 := by
    apply (add_le_add_iff_right (1 : V)).mp
    rw [sub_add_self_of_le grid.1.le, one_add_one_eq_two]
    exact one_lt_iff_two_le.mp grid.1
  have v4 := (pow_le_pow_right₀ vs (by decide : 4 ≤ 10)).trans grid.2.2.2.le
  have rad := v4.trans (le_mul_of_one_le_left (Arithmetic.zero_le _) one_lt_two.le)
  have large := cubic_seed (two.trans base) poly width base rad
  have posd : 1 ≤ 64*(s-1) := one_le_mul_of_one_le_of_one_le (one_lt_two.le.trans two) vs
  have coeff : curveDegree s+1 ≤ 64*(2*(s-1))*w^3 := by
    refine le_trans ?_ (le_mul_of_one_le_right (Arithmetic.zero_le _) (one_le_pow₀ pos))
    rw [two_mul, mul_add]
    exact add_le_add_right posd _
  exact ⟨one_le_mul_of_one_le_of_one_le pos le_add_self,
    (pow_le_pow_left₀ (Arithmetic.zero_le _) (Arithmetic.mul_le_mul_left coeff) 3).trans large⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
