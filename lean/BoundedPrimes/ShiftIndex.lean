import BoundedPrimes.Reveals

/-! Index the four shifted families by two low bits and an interior source index. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {l N D W b z i j : V} {r T : V → V → V}


noncomputable def lane (z : V) := z%2
noncomputable def across (z : V) := 1-lane z
noncomputable def distance (z : V) := 1+z/2%2
noncomputable def sourceIndex (z : V) := z/2/2
noncomputable def shiftLength (l : V) := 2*(2*(l-2))
noncomputable def sourceAxis (l z : V) := axis (2*l) (lane z) (sourceIndex z)

lemma lane_range (z : V) : lane z < 2 := mod_lt _ zero_lt_two
lemma across_range (z : V) : across z < 2 := (sub_le_self _ _).trans_lt one_lt_two
lemma lane_diff (z : V) : lane z ≠ across z := by
  have h := lane_range z
  rw [← one_add_one_eq_two,lt_succ_iff_le] at h
  rcases le_one_iff_eq_zero_or_one.mp h with e | e <;> simp [across,e]

lemma distance_range (z : V) : 0 < distance z ∧ distance z ≤ 2 := by
  have h : z/2%2 ≤ 1 := lt_succ_iff_le.mp ((mod_lt (z/2) zero_lt_two).trans_eq one_add_one_eq_two.symm)
  exact ⟨pos_iff_one_le.mpr le_self_add,(add_le_add_right h _).trans_eq one_add_one_eq_two⟩

lemma source_top (hl : 2 ≤ l) (hz : z < shiftLength l) :
    sourceIndex z + distance z < l := by
  have x : z/2 < 2*(l-2) := div_lt_of_lt_mul (by rw [mul_comm]; exact hz)
  have y : sourceIndex z < l-2 := div_lt_of_lt_mul (by rw [mul_comm]; exact x)
  exact (add_lt_add_of_lt_of_le y (distance_range z).2).trans_eq (sub_add_self_of_le hl)

lemma source_inside (hl : 2 ≤ l) (hz : z < shiftLength l) : sourceIndex z < l :=
  le_self_add.trans_lt (source_top hl hz)

lemma shift_index_inj (a : lane i = lane j) (b : sourceIndex i = sourceIndex j)
    (c : distance i = distance j) : i = j := by
  have e : i/2%2 = j/2%2 := add_left_cancel c
  have d : i/2 = j/2 := by
    calc
      _ = 2*(i/2/2)+i/2%2 := (div_add_mod _ _).symm
      _ = 2*(j/2/2)+j/2%2 := by unfold sourceIndex at b; rw [b,e]
      _ = _ := div_add_mod _ _
  calc
    _ = 2*(i/2)+i%2 := (div_add_mod _ _).symm
    _ = 2*(j/2)+j%2 := by unfold lane at a; rw [a,d]
    _ = _ := div_add_mod _ _

end FFL.FirstOrder.Arithmetic.BoundedPrimes
