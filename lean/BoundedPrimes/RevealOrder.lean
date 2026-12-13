import BoundedPrimes.RevealDifference

/-! Interleave two words and reverse their reveal ranks so the existing suffix trees average the latest ranks first. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}


noncomputable def axis (n b i : V) := n-(b+2*i+1)

lemma axis_rank (hb : b < 2) (hi : i < l) :
    axis (2*l) b i+(b+2*i+1) = 2*l :=
  sub_add_self_of_le (succ_le_iff_lt.mpr (pack_lt hb hi))

lemma axis_lt (hb : b < 2) (hi : i < l) : axis (2*l) b i < 2*l := by
  apply succ_le_iff_lt.mp
  apply le_trans _ (axis_rank hb hi).le
  exact add_le_add_right le_add_self _

lemma axis_order (hb : b < 2) (hc : c < 2) (hi : i < j) (hj : j < l) :
    axis (2*l) c j < axis (2*l) b i := by
  have rank : b+2*i < c+2*j := (pack_lt hb hi).trans_le le_add_self
  by_contra! h
  have bad := add_lt_add_of_le_of_lt h (add_lt_add_left rank 1)
  rw [axis_rank hb (hi.trans hj),axis_rank hc hj] at bad
  exact lt_irrefl _ bad

lemma axis_inj (hb : b < 2) (hc : c < 2) (hi : i < l) (hj : j < l)
    (eq : axis (2*l) b i = axis (2*l) c j) : b = c ∧ i = j := by
  have left := axis_rank hb hi
  rw [eq] at left
  have h : b+2*i = c+2*j := add_right_cancel (add_left_cancel (left.trans (axis_rank hc hj).symm))
  exact ⟨(low_pack hb i).symm.trans ((congrArg (·%2) h).trans (low_pack hc j)),
    (high_pack hb i).symm.trans ((congrArg (·/2) h).trans (high_pack hc j))⟩

lemma axis_ne (hb : b < 2) (hc : c < 2) (hi : i < l) (hj : j < l)
    (ne : b ≠ c) : axis (2*l) b i ≠ axis (2*l) c j :=
  fun eq => ne (axis_inj hb hc hi hj eq).1

lemma axis_before (hb : b < 2) (hj : j < l)
    (e : axis (2*l) b i ≤ axis (2*l) b j) : j ≤ i :=
  le_of_not_gt (fun h => e.not_gt (axis_order hb hb h hj))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
