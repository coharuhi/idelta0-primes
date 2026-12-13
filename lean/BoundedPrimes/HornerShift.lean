import BoundedPrimes.HornerLinear
import BoundedPrimes.RootCover

/-! Evaluation of a padded constant and of a polynomial shifted by one slot. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h n a b c x y z u v t i d : V}


namespace PolySpace

variable (R : PolySpace p w K h) (F : WordField p)
include R

lemma eval_constant (ht : t < p) (init : ∀ i < h, slot w p a i = 0)
    (last : slot w p a h = c) : F.Evaluates w K (h+1) a t c := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨z,lz,hz⟩ := F.horner_exists R.hp R.hk le_rfl ht a
  have partialEq (i : V) : i ≤ h → slot w p z i = 0 := by
    induction i using ISigma0.succ_induction
    · definability
    case zero => exact fun _ => hz.1
    case succ i ih =>
      intro hi
      have l := succ_le_iff_lt.mp hi
      rw [hz.2 i (lt_succ_iff_le.mpr l.le), init i l, ih l.le, F.mul_zero ht, F.add_zero F.pow.pos]
  refine ⟨z, lz, hz, ?_⟩
  rw [hz.2 h (lt_add_one _), partialEq h le_rfl, F.mul_zero ht,
    F.add_zero (slot_lt R.hp _ _), last]

lemma eval_shift (ht : t < p) (ha : F.Evaluates w K (h+1) a t x)
    (first : slot w p a 0 = 0) (step : ∀ i < h, slot w p b i = slot w p a (i+1))
    (last : slot w p b h = 0) : F.Evaluates w K (h+1) b t (F.mul t x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, lv, hv⟩ := F.horner_exists R.hp R.hk le_rfl ht b
  have partialEq (i : V) : i ≤ h → slot w p v i = slot w p u (i+1) := by
    induction i using ISigma0.succ_induction
    · definability
    case zero =>
      intro hi
      rw [hv.1, hu.2 0 (lt_succ_iff_le.mpr hi), first, hu.1, F.mul_zero ht, F.add_zero F.pow.pos]
    case succ i ih =>
      intro hi
      have l := succ_le_iff_lt.mp hi
      rw [hv.2 i (lt_succ_iff_le.mpr l.le), hu.2 _ (lt_succ_iff_le.mpr hi), step i l, ih l.le]
  refine ⟨v, lv, hv, ?_⟩
  rw [hv.2 h (lt_add_one _), partialEq h le_rfl, last,
    F.zero_add (F.closed.mul_lt _ ht _ (slot_lt R.hp _ _))]

end PolySpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
