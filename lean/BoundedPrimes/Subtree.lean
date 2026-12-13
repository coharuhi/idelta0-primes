import BoundedPrimes.EstimateTree

/-! Restrict a tree on N·L leaves to the row with high word i < L.
At a node z, replace its leading 1 by the path to node L+i. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {L N i z : V}

noncomputable def branch (L i z : V) := (L+i)*level z + (z-level z)

theorem branch_children (L i : V) (hz : 0 < z) :
    branch L i (2*z) = 2*branch L i z ∧ branch L i (2*z+1) = 2*branch L i z + 1 := by
  have ge := (level_spec hz).1
  have r : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  unfold branch
  rw [level_left hz, ← Arithmetic.mul_sub ge, r, level_right hz, mul_left_comm (L+i) 2,
    mul_add, add_assoc]
  exact ⟨rfl, rfl⟩

lemma branch_level (hi : i < L) (hz : 0 < z) :
    0 < branch L i z ∧ branch L i z < (2*L)*level z := by
  have low := lt_of_le_of_lt (Arithmetic.zero_le _) hi
  have l : z-level z < level z :=
    (Arithmetic.tsub_lt_iff_left (level_spec hz).1).mpr (by rw [← two_mul]; exact (level_spec hz).2)
  have lim : L+i < 2*L := by rw [two_mul]; exact add_lt_add_right hi _
  exact ⟨lt_of_lt_of_le (mul_pos (lt_of_lt_of_le low le_self_add) (level_pow z).range_pos)
      le_self_add, by rw [mul_comm (2*L)]; exact join_lt l lim⟩

lemma branch_range (hi : i < L) (hn : Pow2 N) (hz : 0 < z) (lt : z < 2*N) :
    0 < branch L i z ∧ branch L i z < 2*(L*N) := by
  have le : level z ≤ N := ((level_pow z).range_pow2.le_iff_lt_two hn).mpr
    (lt_of_le_of_lt (level_spec hz).1 lt)
  have h := branch_level hi hz
  exact ⟨h.1, by rw [← mul_assoc]; exact lt_of_lt_of_le h.2 (Arithmetic.mul_le_mul_left le)⟩

lemma branch_inside (hi : i < L) (hn : Pow2 N) (hz : 0 < z) (lt : z < N) :
    0 < branch L i z ∧ branch L i z < L*N := by
  have le : 2*level z ≤ N := ((level_pow z).succ.range_pow2.le_iff_lt_two hn).mpr
    (mul_lt_mul_of_pos_left (lt_of_le_of_lt (level_spec hz).1 lt) zero_lt_two)
  have h := branch_level hi hz
  rw [mul_comm 2 L, mul_assoc] at h
  exact ⟨h.1, lt_of_lt_of_le h.2 (Arithmetic.mul_le_mul_left le)⟩

lemma branch_leaf (L i : V) (hn : Pow2 N) {y : V} (hy : y < N) :
    branch L i (N+y) = L*N+(i*N+y) := by
  have l : N+y < 2*N := by rw [two_mul]; exact add_lt_add_right hy _
  rw [branch, level_eq hn le_self_add l, add_tsub_cancel_left, add_mul, add_assoc]

theorem SeedRow.subtree {p : V → V} {A : V → Prop} {D η : V}
    (row : SeedRow (L*N) D η A p) (hi : i < L) (hn : Pow2 N) :
    SeedRow N D η (fun y => A (i*N+y)) (fun z => p (branch L i z)) := by
  constructor
  · intro z hz lt
    have h := branch_range hi hn hz lt
    exact row.bound _ h.1 h.2
  · intro y hy
    have lim : i*N+y < L*N := by rw [mul_comm L N]; exact join_lt hy hi
    rw [branch_leaf L i hn hy, row.leaf _ lim]
  · have step (z : V) (hz : 0 < z) := branch_children L i hz
    constructor
    · intro z hz lt
      have h := branch_inside hi hn hz lt
      simp only [(step z hz).1, (step z hz).2]
      exact row.tree.1 _ h.1 h.2
    · intro z hz lt
      have h := branch_inside hi hn hz lt
      simp only [(step z hz).1, (step z hz).2]
      exact row.tree.2 _ h.1 h.2

end FFL.FirstOrder.Arithmetic.BoundedPrimes
