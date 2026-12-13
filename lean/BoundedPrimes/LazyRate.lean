import BoundedPrimes.LazyContraction

/-! A denominator-independent precision bound for a single step. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


lemma center_cost_bound (one : 1 ≤ n) (le : a*E ≤ b) :
    a*centerFee n w (2*E) (2*b) ≤ 32*n^4*b^2*w := by
  have t : n ≤ n^4 := by
    have e := le_mul_of_one_le_right (Arithmetic.zero_le n) one
    have g : n ≤ n^2 := by rw [sq]; exact e
    rw [pow_four_eq_sq_sq,sq (n^2)]
    exact g.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans g))
  calc
    _ = 32*b*w*(n*(a*E)) := by unfold centerFee fee; grind only
    _ ≤ 32*b*w*(n^4*b) := Arithmetic.mul_le_mul_left (times_le t le)
    _ = _ := by grind only

lemma motion_cost_bound (hl : 2 ≤ l) (prec : a ≤ W) :
    a*motionCost (2*l) (2*l*b) D ≤ 512*(2*l)^4*b^2*(W*D) := by
  have t : motionCost (2*l) (2*l*b) D ≤ gapFee l b (2*l*b) D :=
    le_self_add.trans (le_self_add.trans le_self_add)
  exact (times_le prec (t.trans (gap_polynomial_bound hl))).trans_eq (by grind only)

theorem step_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*stepFee l b D W E ≤ 33328*(2*l)^4*b^2*(W*D) := by
  have g := spectral_error_bound (D := D) hl le prec
  have t : 32*(a*motionCost (2*l) (2*l*b) D) ≤ 32*(512*(2*l)^4*b^2*(W*D)) :=
    Arithmetic.mul_le_mul_left (motion_cost_bound hl prec)
  have c : 512*(a*centerFee (2*l) (W*D) (2*E) (2*b)) ≤ 512*(32*(2*l)^4*b^2*(W*D)) :=
    Arithmetic.mul_le_mul_left (center_cost_bound (one_lt_two.le.trans (motion_size hl).1) le)
  apply le_of_balance (add_le_add (add_le_add g t) c)
  unfold stepFee
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
