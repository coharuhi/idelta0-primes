import BoundedPrimes.FirstPredictor

/-! Give every binary-tree node a canonical suffix word. Its unused low bits
are zero, so both child words are obtained by forcing the next position. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N z v b : V}

def Padded (n N z y : V) : Prop :=
  y < N ∧ ∀ i < n, digit i y = 1 ↔ n-log z ≤ i ∧ digit (i-(n-log z)) (z-level z) = 1

theorem padded_unique (hn : Exponential n N) (z : V) : ∃! y, Padded n N z y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => n-log z ≤ i ∧ digit (i-(n-log z)) (z-level z) = 1
  have d : 𝚺ᴬ₀.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hn

noncomputable def nodeWord (hn : Exponential n N) (z : V) :=
  Classical.choose! (padded_unique hn z)

theorem padded_spec (hn : Exponential n N) (z : V) :
    Padded n N z (nodeWord hn z) := (Classical.choose!_eq_iff_right (padded_unique hn z)).mp rfl

instance node_word_bounded (hn : Exponential n N) : Bounded₁ (nodeWord hn) :=
  ⟨&N, fun v => by simpa using (padded_spec hn (v 0)).1.le⟩

instance node_word_defined (hn : Exponential n N) : 𝚺ᴬ₀.DefinableFunction₁ (nodeWord hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun y z => Padded n N z y) := by unfold Padded; definability
  exact d.of_iff (fun _ => Classical.choose!_eq_iff_right _)

theorem node_leaf_word (hn : Exponential n N) {y : V} (hy : y < N) :
    n-log (N+y) = 0 ∧ nodeWord hn (N+y) = y := by
  have l : N+y < 2*N := by rw [two_mul]; exact add_lt_add_right hy _
  have level' := level_eq hn.range_pow2 (show N ≤ N+y from le_self_add) l
  have log' := log_eq_of_pos (lt_of_lt_of_le hn.range_pos le_self_add) hn le_self_add l
  have eq : n-log (N+y) = 0 := by rw [log', sub_self]
  refine ⟨eq, word_ext hn (padded_spec hn _).1 hy ?_⟩
  intro i hi
  simpa [eq, level'] using (padded_spec hn (N+y)).2 i hi

lemma shift_index {j i : V} (h : j < i) : i-j = i-(j+1)+1 := by
  apply (add_right_cancel (b := j))
  rw [sub_add_self_of_le h.le, add_assoc, add_comm 1 j, sub_add_self_of_le (succ_le_iff_lt.mpr h)]

theorem node_force (hn : Exponential n N) (lt : log z < n)
    (dep : log v = log z + 1) (step : v - level v = 2*(z-level z) + b) (hb : b < 2) :
    Force n (n-log v) (nodeWord hn z) (nodeWord hn v) (b = 1) := by
  let j := n-log v
  have eq : n-log z = j+1 := by unfold j; rw [dep, ← shift_index lt]
  intro i hi
  rw [(padded_spec hn v).2 i hi, (padded_spec hn z).2 i hi, eq]
  change (j ≤ i ∧ digit (i-j) (v-level v) = 1) ↔
    i = j ∧ b = 1 ∨ i ≠ j ∧ (j+1 ≤ i ∧ digit (i-(j+1)) (z-level z) = 1)
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l.not_ge, l.ne, (l.trans (lt_add_one j)).not_ge]
  · have bit : digit 0 (v-level v) = b := by
      rw [digit_low, step, mod_mul_add' _ _ zero_lt_two, mod_eq_self_of_lt hb]
    simp [bit]
  · have l' : i-(j+1) < log z := by
      apply (Arithmetic.tsub_lt_iff_left (succ_le_iff_lt.mpr l)).mpr
      rw [← eq, add_comm, sub_add_self_of_le lt.le]
      exact hi
    have same : digit (i-j) (v-level v) = digit (i-(j+1)) (z-level z) := by
      rw [shift_index l, digit_succ l', step, div_mul_add' _ _ hb]
    simp [l.le, l.ne', succ_le_iff_lt.mpr l, same]

theorem node_children (hn : Exponential n N) (hz : 0 < z) (lt : z < N) :
    ∃ j < n, n-log z = j+1 ∧ n-log (2*z) = j ∧ n-log (2*z+1) = j ∧
      Force n j (nodeWord hn z) (nodeWord hn (2*z)) False ∧
      Force n j (nodeWord hn z) (nodeWord hn (2*z+1)) True := by
  have l := ((level_pow z).monotone_iff hn).mpr (lt_of_le_of_lt (level_spec hz).1 lt)
  have dl := log_two_mul_of_pos hz
  have dr := log_two_mul_add_one_of_pos hz
  have ge := (level_spec hz).1
  have left : 2*z - level (2*z) = 2*(z-level z) + 0 := by
    rw [add_zero, level_left hz, Arithmetic.mul_sub ge]
  have right : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  have lt' : n-(log z+1) < n := by
    apply succ_le_iff_lt.mp
    rw [← shift_index l]
    exact sub_le_self _ _
  refine ⟨_, lt', shift_index l, by rw [dl], by rw [dr], ?_, ?_⟩
  · simpa [dl] using
      node_force hn l dl left zero_lt_two
  · simpa [dr] using node_force hn l dr right one_lt_two

end FFL.FirstOrder.Arithmetic.BoundedPrimes
