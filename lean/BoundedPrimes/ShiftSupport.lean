import BoundedPrimes.ShiftShear

/-! Track the exact input positions capable of influencing a revealed prefix after one shift shear. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}


lemma same_digit_by_one {x : V} (h : digit x y = 1 ↔ digit x z = 1) :
    digit x y = digit x z := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one x y) with a | a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one x z) with b | b <;> simp [a,b] at h ⊢

lemma shift_preserves_bit (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hc : c < 2) (hy : y < N) (hz : z < N) (flip : AxisFlip (2*l) j y z)
    (hi : i < 2*l) (other : i ≠ j)
    (clear : ∀ k < l, i = axis (2*l) b k → k+d < l → axis (2*l) c (k+d) ≠ j) :
    digit i (T y) = digit i (T z) := by
  have ctrl : ShiftControl l b c d i y ↔ ShiftControl l b c d i z := by
    constructor
    · rintro ⟨k,hk,e,lt,on⟩
      exact ⟨k,hk,e,lt,(flip.1 _ (axis_lt hc lt) (clear _ hk e lt)).symm.trans on⟩
    · rintro ⟨k,hk,e,lt,on⟩
      exact ⟨k,hk,e,lt,(flip.1 _ (axis_lt hc lt) (clear _ hk e lt)).trans on⟩
  apply same_digit_by_one
  rw [(act y hy).2 i hi,(act z hz).2 i hi,ctrl,flip.1 i hi other]

theorem shift_prefix (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2)
    (hy : y < N) (hz : z < N) (flip : AxisFlip (2*l) j y z)
    (src : j ≤ axis (2*l) b i)
    (miss : ∀ k < i, k+d < l → axis (2*l) c (k+d) ≠ j) :
    ∀ x < 2*l, axis (2*l) b i < x → digit x (T y) = digit x (T z) := by
  intro x hx gt
  apply shift_preserves_bit act hc hy hz flip hx (src.trans_lt gt).ne'
  rintro k hk rfl lt
  have le := axis_before hb hk gt.le
  exact miss k (lt_of_le_of_ne le (by rintro rfl; exact lt_irrefl _ gt)) lt

theorem shift_toggle (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hi : i < l) (top : i+d < l) (hy : y < N) :
    digit (axis (2*l) b i) (T y) = 1 ↔
      digit (axis (2*l) b i) y ≠ digit (axis (2*l) c (i+d)) y := by
  rw [(act y hy).2 _ (axis_lt hb hi),shift_control_iff hb hi]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (axis (2*l) b i) y) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (axis (2*l) c (i+d)) y) with g | g <;>
      simp [f,g,top,axis_lt hb hi]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
