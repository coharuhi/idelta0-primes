import BoundedPrimes.Union

/-!
§2, equations (1) and (2). Number the nodes from 1, with children 2z
and 2z+1. If B = 2^t, the leaves have indices B through 2B-1.
We represent a signed value by the difference of two numerators on
a common scale. This lets all inductions stay in arithmetic.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {t B e d : V} {p q : V → V}

/-- One direction of the averaging inequality for the difference p - q. -/
def GapTree (B e : V) (p q : V → V) : Prop :=
  ∀ z, 0 < z → z < B →
    2 * p z + (q (2*z) + q (2*z+1)) ≤
      2 * q z + (p (2*z) + p (2*z+1)) + 2 * e

/-- Two-sided averaging error for a single nonnegative numerator. -/
def AverageTree (B e : V) (p : V → V) : Prop :=
  GapTree B e p (fun _ => 0) ∧ GapTree B e (fun _ => 0) p

lemma children {z : V} (hz : 0 < z) (lt : z < B) :
    0 < 2*z ∧ 2*z < 2*B ∧ 0 < 2*z+1 ∧ 2*z+1 < 2*B := by
  have pos := mul_pos zero_lt_two hz
  have l : 2*z+1 < 2*B :=
    lt_of_lt_of_le (by rw [mul_add, mul_one]; exact add_lt_add_right one_lt_two _)
      (Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr lt))
  exact ⟨pos, (lt_add_one _).trans l, pos.trans (lt_add_one _), l⟩

private lemma combine_children {x y u v s r : V}
    (h : 2*x + (u+v) ≤ 2*y + (s+r) + 2*e)
    (l : s ≤ u+d) (rr : r ≤ v+d) : x ≤ y + (d+e) := by
  have sr : s+r ≤ (u+v)+2*d := by
    rw [two_mul, add_add_add_comm]
    exact (add_le_add_left l r).trans (add_le_add_right rr _)
  have he := h.trans (add_le_add_left (add_le_add_right sr (2*y)) (2*e))
  apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
  apply (add_le_add_iff_right (u+v)).mp
  simpa only [mul_add, add_assoc, add_comm, add_left_comm] using he

/-- The induction predicate only refers to bounded-definable functions.
At height i we treat all z with B ≤ z * 2^i. -/
theorem GapTree.root [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q]
    (h : GapTree B e p q) (pow : Exponential t B)
    (leaf : ∀ z, B ≤ z → z < 2*B → p z ≤ q z + d) :
    p 1 ≤ q 1 + (d + t*e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have aux (i : V) : ∀ w ≤ B, Exponential i w → ∀ z < 2*B,
      0 < z → B ≤ z*w → p z ≤ q z + (d + i*e) := by
    induction i using ISigma0.succ_induction
    · definability
    case zero =>
      intro w _ hw z l _ b
      rw [Exponential.zero_uniq hw, mul_one] at b
      simpa using leaf z b l
    case succ i ih =>
      intro w hw hex z l hz b
      rcases lt_or_ge z B with lt | ge
      · obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp hex
        have r := ih v (le_trans le_two_mul_left hw) hv
        obtain ⟨pl, ll, pr, lr⟩ := children hz lt
        have b' : B ≤ 2*z*v := by rwa [mul_comm 2 z, mul_assoc]
        have b'' : B ≤ (2*z+1)*v := b'.trans (Arithmetic.mul_le_mul_right le_self_add)
        rw [add_mul, one_mul, ← add_assoc d]
        exact combine_children (h z hz lt) (r _ ll pl b') (r _ lr pr b'')
      · exact (leaf z ge l).trans (add_le_add_right le_self_add _)
  have b := pos_iff_one_le.mp pow.range_pos
  have lt : 1 < 2*B := lt_of_lt_of_le one_lt_two (by simpa using b)
  exact aux t B le_rfl pow 1 lt zero_lt_one (by simp)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
