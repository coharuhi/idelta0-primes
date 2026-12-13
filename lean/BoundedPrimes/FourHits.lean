import BoundedPrimes.Rank

/-! Extract four ordered positions from an internal count. The rank sequence
is definable in the model, including at a nonstandard width. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w M u m i j : V} {a : ℕ} {R : V → V} {P : V → Prop}

lemma MaskRank.reflect (rank : MaskRank w m R) (hi : i < w) (lt : R i < R j) :
    i < j := by
  by_contra! h
  have run : Running w (fun k => digit k m) R := rank
  exact lt.not_ge (run.mono h hi.le)

theorem four_hits [𝚺ᴬ₀.DefinablePred P] (room : CountRoom X a)
    (hm : Exponential w M) (short : w ≤ (log X)^a)
    (cnt : CountOf w P u) (big : 4 ≤ u) :
    ∃ r s t v, r < s ∧ s < t ∧ t < v ∧ v < w ∧ P r ∧ P s ∧ P t ∧ P v := by
  obtain ⟨m, ⟨lm, spec⟩, _⟩ := bit_comprehension (P := P) hm
  obtain ⟨F, _, _, ranks⟩ := mask_ranks room short M
  have rank := ranks _ lm
  have run : Running w (fun i => digit i m) (F m) := rank
  have eq : F m w = u := by
    apply Sums.unique _ cnt
    apply run.sums.congr
    intro i hi
    by_cases hit : P i
    · simp [truthBit, hit, (spec i hi).mpr hit]
    · have z := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
        (mt (spec i hi).mp hit)
      simp [truthBit, hit, z]
  rw [← eq] at big
  have l : (2 : V)+1 < F m w := by
    apply succ_le_iff_lt.mp
    rw [add_assoc, one_add_one_eq_two, ← two_mul, two_mul_two_eq_four]
    exact big
  obtain ⟨v, hv, pv, ev⟩ := rank.surjective l
  obtain ⟨t, ht, pt, et⟩ := rank.surjective ((lt_add_one _).trans l)
  have l' := one_lt_two.trans ((lt_add_one _).trans l)
  obtain ⟨s, hs, ps, es⟩ := rank.surjective l'
  obtain ⟨r, hr, pr, er⟩ := rank.surjective (zero_lt_one.trans l')
  exact ⟨r, s, t, v, rank.reflect hr (by rw [er, es]; exact zero_lt_one),
    rank.reflect hs (by rw [es, et]; exact one_lt_two),
    rank.reflect ht (by rw [et, ev]; exact lt_add_one _), hv,
    (spec _ hr).mp pr, (spec _ hs).mp ps, (spec _ ht).mp pt, (spec _ hv).mp pv⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
