import BoundedPrimes.ShiftSupport

/-! A shifted difference is odd in both its source position and its last position. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}


lemma xor_change_left {x y z : V} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ne : x ≠ y) : ¬ (x ≠ z ↔ y ≠ z) := by
  rcases le_one_iff_eq_zero_or_one.mp hx with a | a <;>
    rcases le_one_iff_eq_zero_or_one.mp hy with t | t <;>
    rcases le_one_iff_eq_zero_or_one.mp hz with w | w <;> simp [a,t,w] at ne ⊢

theorem shift_odd (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (ne : b ≠ c) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (which : j = axis (2*l) b i ∨ j = axis (2*l) c (i+d)) :
    OddAt (2*l) N j (fun y => f (T y)) (fun y => g (T y)) := by
  have early : i < i+d := by simpa using add_lt_add_right hd i
  have hi := early.trans top
  have diff := axis_ne hb hc hi top ne
  intro y hy z hz flip
  have src : j ≤ axis (2*l) b i := by
    rcases which with rfl | rfl
    · exact le_rfl
    · exact (axis_order hb hc early top).le
  have miss (k : V) (hk : k < i) (lt : k+d < l) : axis (2*l) c (k+d) ≠ j := by
    rcases which with rfl | rfl
    · exact axis_ne hc hb lt hi ne.symm
    · exact (axis_order hc hc (add_lt_add_left hk d) top).ne'
  apply (h _ (act y hy).1 _ (act z hz).1 (shift_prefix act hb hc hy hz flip src miss)).2
  intro eq
  have q : digit (axis (2*l) b i) (T y) = 1 ↔ digit (axis (2*l) b i) (T z) = 1 := by rw [eq]
  rw [shift_toggle act hb hi top hy,shift_toggle act hb hi top hz] at q
  rcases which with rfl | rfl
  · rw [flip.1 _ (axis_lt hc top) diff.symm] at q
    exact xor_change_left (digit_le_one _ _) (digit_le_one _ _) (digit_le_one _ _) flip.2 q
  · rw [flip.1 _ (axis_lt hb hi) diff,ne_comm (a := digit (axis (2*l) b i) z),
      ne_comm (a := digit (axis (2*l) b i) z)] at q
    exact xor_change_left (digit_le_one _ _) (digit_le_one _ _) (digit_le_one _ _) flip.2 q

end FFL.FirstOrder.Arithmetic.BoundedPrimes
