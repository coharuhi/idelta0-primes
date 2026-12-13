import BoundedPrimes.CurveFactor

/-! Enumerate all grid digits except j by moving the last digit to its place. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

open Classical in
noncomputable def omitDigit (s j i : V) := if i = j then s-1 else i

theorem omit_defined (s : V) : DefinableBoundedFunction₂ (omitDigit s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : 𝚺ᴬ₀.DefinableRel₃ (fun y j i => (i=j ∧ y=s-1) ∨ (i≠j ∧ y=i)) := by definability
  have b : DefinableBoundedFunction₂ (fun (_ i : V) => s+i) := by definability
  obtain ⟨B,hB⟩ := b.1
  refine ⟨⟨B,fun v => le_trans ?_ (hB v)⟩,g.of_iff ?_⟩
  · change omitDigit s (v 0) (v 1) ≤ s+v 1
    unfold omitDigit
    split
    · exact (sub_le_self _ _).trans le_self_add
    · exact le_add_self
  · intro v
    by_cases h : v 2 = v 1 <;> simp [h, omitDigit]

instance omit_bounded (s : V) : Bounded₂ (omitDigit s) := (omit_defined s).1
instance omit_formula (s : V) : 𝚺ᴬ₀.DefinableFunction₂ (omitDigit s) := (omit_defined s).2

variable {s i j l : V}

lemma pred_below (h : 0 < s) : s-1 < s :=
  succ_le_iff_lt.mp (sub_add_self_of_le (pos_iff_one_le.mp h)).le

lemma omitted_lt (h : 0 < s) (hi : i < s-1) (j : V) :
    omitDigit s j i < s ∧ omitDigit s j i ≠ j := by
  by_cases e : i = j
  · subst j
    rw [omitDigit, ite_eq_left rfl]
    exact ⟨pred_below h,hi.ne'⟩
  · rw [omitDigit, ite_eq_right e]
    exact ⟨hi.trans (pred_below h),e⟩

lemma omitted_hits (hj : j < s) (hl : l < s) (ne : l ≠ j) :
    ∃ i < s-1, omitDigit s j i = l := by
  have pos := pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) hj)
  have last (x : V) (lt : x < s) : x ≤ s-1 :=
    (add_le_add_iff_right (1 : V)).mp (by rw [sub_add_self_of_le pos]; exact succ_le_iff_lt.mpr lt)
  rcases (last l hl).eq_or_lt with e | lt
  · exact ⟨j,lt_of_le_of_ne (last j hj) (by rwa [← e, ne_comm]), by simp [omitDigit,e]⟩
  · exact ⟨l,lt,by simp [omitDigit,ne]⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
