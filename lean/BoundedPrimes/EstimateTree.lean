import BoundedPrimes.NodeWord
import BoundedPrimes.SeedOracle

/-! Convert the suffix recurrence into a tree in heap order. Scale by W to
obtain an integral error D and denominator W·D, regardless of divisibility. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N D W : V} {A : V → Prop} {r : V → V → V}

noncomputable def asTree (hn : Exponential n N) (W : V) (r : V → V → V) (z : V) : V :=
  W * r (n-log z) (nodeWord hn z)

theorem Estimates.tree (h : Estimates A n N D W r) (hn : Exponential n N) :
    SeedRow N (W*D) D A (asTree hn W r) := by
  constructor
  · intro z _ _
    exact Arithmetic.mul_le_mul_left (h.range _ (sub_le_self _ _) _ (padded_spec hn z).1)
  · intro y hy
    obtain ⟨j, v⟩ := node_leaf_word hn hy
    rw [asTree, j, v, h.leaves _ hy, mul_assoc]
  · have step (z : V) (hz : 0 < z) (lt : z < N) : ¬ Apart (2*D)
        (2*asTree hn W r z) (asTree hn W r (2*z) + asTree hn W r (2*z+1)) := by
      obtain ⟨j, hj, eq, l, u, f, g⟩ := node_children hn hz lt
      unfold asTree
      rw [eq, l, u]
      exact h.step _ hj _ (padded_spec hn _).1 _ (padded_spec hn _).1 _ (padded_spec hn _).1 f g
    constructor
    · intro z hz lt
      simpa only [add_zero, zero_add, mul_zero] using
        (le_of_not_gt (fun b => step z hz lt (Or.inl b)) :
          2*asTree hn W r z ≤ asTree hn W r (2*z) + asTree hn W r (2*z+1) + 2*D)
    · intro z hz lt
      simpa only [add_zero, zero_add, mul_zero] using
        (le_of_not_gt (fun b => step z hz lt (Or.inr b)) :
          asTree hn W r (2*z) + asTree hn W r (2*z+1) ≤ 2*asTree hn W r z + 2*D)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
