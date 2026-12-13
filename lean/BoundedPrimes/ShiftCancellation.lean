import BoundedPrimes.ShiftEven

/-! Any two different shifted reveal terms have an explicit cancelling bit. The equal-last-position case uses the larger source. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}


lemma other_lane_unique (hb : b < 2) (hc : c < 2) (hu : u < 2) (ne : b ≠ c) (nu : u ≠ c) :
    b = u := by
  rw [← one_add_one_eq_two,lt_succ_iff_le] at hb hc hu
  rcases le_one_iff_eq_zero_or_one.mp hb with t | t <;>
    rcases le_one_iff_eq_zero_or_one.mp hc with r | r <;>
    rcases le_one_iff_eq_zero_or_one.mp hu with w | w <;> grind

def CancelAxis (n N : V) (f g f' g' : V → V) : Prop :=
  ∃ k < n, (OddAt n N k f g ∧ EvenAt n N k f' g') ∨
    (OddAt n N k f' g' ∧ EvenAt n N k f g)

theorem shift_cancel
    (t : BlockShear (2*l) N (ShiftControl l b c d) T)
    (w : BlockShear (2*l) N (ShiftControl l u v e) U)
    (hb : b < 2) (hc : c < 2) (bc : b ≠ c) (hd : 0 < d) (ti : i+d < l)
    (hu : u < 2) (hv : v < 2) (uv : u ≠ v) (he : 0 < e) (tj : j+e < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (q : RevealAt (2*l) N (axis (2*l) u j) f' g')
    (diff : ¬ (b=u ∧ i=j ∧ d=e)) :
    CancelAxis (2*l) N (fun y => f (T y)) (fun y => g (T y))
      (fun y => f' (U y)) (fun y => g' (U y)) := by
  rcases lt_trichotomy (axis (2*l) c (i+d)) (axis (2*l) v (j+e)) with lt | eq | gt
  · exact ⟨_,axis_lt hc ti,.inl ⟨shift_odd t hb hc bc hd ti h (.inr rfl),
      shift_even_later w hu hv he tj q lt⟩⟩
  · obtain ⟨rfl,same⟩ := axis_inj hc hv ti tj eq
    have := other_lane_unique hb hc hu bc uv
    subst u
    rcases lt_trichotomy i j with lt | rfl | gt
    · have hj : j < l := le_self_add.trans_lt tj
      exact ⟨_,axis_lt hb hj,.inr ⟨shift_odd w hb hc bc he tj q (.inl rfl),
        shift_even_source t hb hc bc hd ti h lt hj⟩⟩
    · exact (diff ⟨rfl,rfl,add_left_cancel same⟩).elim
    · have hi : i < l := le_self_add.trans_lt ti
      exact ⟨_,axis_lt hb hi,.inl ⟨shift_odd t hb hc bc hd ti h (.inl rfl),
        shift_even_source w hb hc bc he tj q gt hi⟩⟩
  · exact ⟨_,axis_lt hv tj,.inr ⟨shift_odd w hu hv uv he tj q (.inr rfl),
      shift_even_later t hb hc hd ti h gt⟩⟩

theorem CancelAxis.orthogonal (h : CancelAxis n N f g f' g') (hn : Exponential n N)
    (a : MeanTree n N E (fun y => f y*f' y+g y*g' y) r)
    (w : MeanTree n N F (fun y => f y*g' y+g y*f' y) s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨_,hk,cancel⟩ := h
  exact flip_orthogonal hn hk cancel a w hr hs

end FFL.FirstOrder.Arithmetic.BoundedPrimes
