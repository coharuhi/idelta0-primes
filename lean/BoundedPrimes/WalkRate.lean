import BoundedPrimes.WalkBounds

/-! Choose precision before seeing the sequence of tests. Each dyadic decay factor costs only a polynomial increase in precision. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma standard_brief (m : ℕ) : Brief (m : V) := by
  apply brief_of_bound (d := 1) (X := ((2^m : ℕ) : V))
  rw [pow_one,(standard_power (V := V) m).log_eq_of_exp]

noncomputable def walkPrecision (n K : V) := 49680*n^4*K

lemma walk_precision_short (hn : Exponential n N) (hk : Brief K) : Brief (walkPrecision n K) := by
  have t := (tree_height_short hn).mono (le_self_add : n ≤ n+1)
  have c : Brief (49680 : V) := by simpa only [Nat.cast_ofNat] using standard_brief (V := V) 49680
  unfold walkPrecision
  rw [pow_four_eq_sq_sq,sq,sq]
  exact (c.mul ((t.mul t).mul (t.mul t))).mul hk

lemma n_le_fourth (one : 1 ≤ n) : n ≤ n^4 := by
  have e := le_mul_of_one_le_right (Arithmetic.zero_le n) one
  have g : n ≤ n^2 := by rw [sq]; exact e
  rw [pow_four_eq_sq_sq,sq (n^2)]
  exact g.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans g))

theorem walk_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*walkLoss l b D W E ≤ 49680*(2*l)^4*b^2*(W*D) := by
  have t := step_error_bound (D := D) hl le prec
  have n4 := n_le_fourth (one_lt_two.le.trans (motion_size hl).1)
  have r : 16352*(2*l*a)*(b^2*D) ≤ 16352*((2*l)^4*W)*(b^2*D) :=
    Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left (times_le n4 prec))
  apply le_of_balance (add_le_add t r)
  unfold walkLoss varianceLoss
  grind only

theorem walk_error_at_precision (hl : 2 ≤ l)
    (le : walkPrecision (2*l) K * E ≤ b) (prec : walkPrecision (2*l) K ≤ W) :
    K*walkLoss l b D W E ≤ W*D*b^2 := by
  have pos : 0 < (49680 : V) :=
    pos_iff_one_le.mpr (le_self_add.trans_eq (show (1 : V)+49679 = 49680 by grind))
  have posn := zero_lt_two.trans_le (motion_size hl).1
  apply (mul_le_mul_iff_right₀ (mul_pos pos (pow_pos posn 4))).mp
  apply le_of_balance (walk_error_bound (D := D) hl le prec)
  unfold walkPrecision
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
