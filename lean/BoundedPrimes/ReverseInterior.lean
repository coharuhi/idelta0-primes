import BoundedPrimes.VectorEnergy

/-! Reverse the order of the interior positions in a short sum and split off exactly the four boundary positions. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


variable {m n k : V}

lemma reversed_in (hi : i < k) : k-(i+1) < k := by
  apply succ_le_iff_lt.mp
  exact le_trans (add_le_add_right le_add_self _) (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).le

lemma reversed_inj (hi : i < k) (hj : j < k) (e : k-(i+1) = k-(j+1)) : i = j := by
  have t := sub_add_self_of_le (succ_le_iff_lt.mpr hi)
  rw [e] at t
  exact add_right_cancel (add_left_cancel (t.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hj)).symm))

lemma Brief.reverse_append (h : Brief n) (eq : m+k = n) (df : DefinableBoundedFunction₁ f) :
    total n f = total m f + total k (fun i => f (n-(i+1))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have lm : m ≤ n := le_self_add.trans_eq eq
  have lk : k ≤ n := le_add_self.trans_eq eq
  have s := h.mono lk
  have d : DefinableBoundedFunction₁ (fun i => f (m+i)) := by definability
  have u : Sums (m+k) f (total n f) := eq.symm ▸ h.tot df
  rw [sum_append u ((h.mono lm).tot df) (s.tot d)]
  apply congrArg (total m f + ·)
  apply s.reindex s (G := fun i j => i+(j+1) = k) (by definability) d
  · intro i hi
    refine ⟨_,⟨reversed_in hi,?_⟩,?_⟩
    · exact (show i + (k-(i+1)+1) = k-(i+1)+(i+1) by ac_rfl).trans
        (sub_add_self_of_le (succ_le_iff_lt.mpr hi))
    · intro j hj
      apply add_right_cancel (b := i+1)
      exact (show j+(i+1) = i+(j+1) by ac_rfl).trans
        (hj.2.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).symm)
  · intro j hj
    have e := sub_add_self_of_le (succ_le_iff_lt.mpr hj)
    exact ⟨_,⟨reversed_in hj,e⟩,fun i hi => add_right_cancel (hi.2.trans e.symm)⟩
  · intro i _ j hj e
    apply congrArg f
    apply add_right_cancel (b := j+1)
    rw [add_assoc,e,eq,sub_add_self_of_le (succ_le_iff_lt.mpr (hj.trans_le lk))]

lemma interior_partition (hl : 2 ≤ l) : 4+2*(l-2) = 2*l := by
  rw [show (4 : V) = 2*2 by grind,← mul_add,add_comm 2 (l-2),sub_add_self_of_le hl]

lemma interior_order (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dr : DefinableBoundedFunction₂ r) (y : V) :
    vectorSum (2*(l-2)) (fun i => r (2*l-(i+1))) y = interior l r y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  obtain ⟨s,t⟩ := interior_size hn hl
  have d : DefinableBoundedFunction₁ (fun i => r (2*l-(i+1)) y) := by definability
  have g : DefinableBoundedFunction₂ (fun i j => r (2*l-(j+2*i+1)) y) := by definability
  exact (s.pack t d).trans (two_columns s g _ t)

theorem split_reveals (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dr : DefinableBoundedFunction₂ r) (y : V) :
    vectorSum (2*l) r y = vectorSum 4 r y + interior l r y := by
  rw [← interior_order hn hl dr y]
  exact ((tree_height_short hn).mono le_self_add).reverse_append (interior_partition hl)
    (matrix_row (matrix_flip dr) y)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
