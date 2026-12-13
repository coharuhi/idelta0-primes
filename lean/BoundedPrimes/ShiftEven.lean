import BoundedPrimes.ShiftOdd

/-! The shifted difference ignores later positions and all later sources of the same type, including those before its own last position. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}


theorem shift_even (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (late : j < axis (2*l) b i)
    (miss : ∀ k ≤ i, k+d < l → axis (2*l) c (k+d) ≠ j) :
    EvenAt (2*l) N j (fun y => f (T y)) (fun y => g (T y)) := by
  have early : i < i+d := by simpa using add_lt_add_right hd i
  have hi := early.trans top
  intro y hy z hz flip
  have prior := shift_prefix act hb hc hy hz flip late.le (fun k hk => miss k hk.le)
  apply (h _ (act y hy).1 _ (act z hz).1 prior).1
  apply shift_preserves_bit act hc hy hz flip (axis_lt hb hi) late.ne'
  intro k hk eq lt
  exact miss k (axis_before hb hk eq.le) lt

theorem shift_even_later (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (late : j < axis (2*l) c (i+d)) :
    EvenAt (2*l) N j (fun y => f (T y)) (fun y => g (T y)) := by
  have early : i < i+d := by simpa using add_lt_add_right hd i
  apply shift_even act hb hc hd top h (late.trans (axis_order hb hc early top))
  intro k hk _
  rcases hk.eq_or_lt with rfl | lt
  · exact late.ne'
  · exact (late.trans (axis_order hc hc (add_lt_add_left lt d) top)).ne'

theorem shift_even_source (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (ne : b ≠ c) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (later : i < j) (hj : j < l) :
    EvenAt (2*l) N (axis (2*l) b j) (fun y => f (T y)) (fun y => g (T y)) :=
  shift_even act hb hc hd top h (axis_order hb hb later hj)
    (fun _ _ lt => axis_ne hc hb lt hj ne.symm)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
