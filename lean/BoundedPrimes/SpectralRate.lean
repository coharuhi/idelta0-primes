import BoundedPrimes.SpectralGap
import BoundedPrimes.WideSupply

/-! A single polynomial bound for the spectral error, independent of both denominators after normalization. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

lemma gap_polynomial (t b D : V) :
    gapFee (t+2) b (2*(t+2)*b) D ≤ 512*(2*(t+2))^4*b^2*D := by
  let slack := 3584*t^4+21824*t^3+49728*t^2+48192*t+14720
  apply le_trans (le_self_add : _ ≤ gapFee (t+2) b (2*(t+2)*b) D+slack*b^2*D)
  apply le_of_eq
  unfold gapFee assemblyFee motionCost shearFee flipFee pullFee normFee fee squareLoss
    crossLoss payBound shiftLength slack
  have ht : t+2-2 = t := add_right_cancel (sub_add_self_of_le le_add_self)
  simp only [ht]
  grind only

theorem gap_polynomial_bound (hl : 2 ≤ l) :
    gapFee l b (2*l*b) D ≤ 512*(2*l)^4*b^2*D := by
  have t := gap_polynomial (l-2) b D
  rwa [sub_add_self_of_le hl] at t

lemma residual_bound (one : 1 ≤ n) (le : a*E ≤ b) :
    a*residual (n*b) (n*(2*E)) ≤ 48*n^4*b^2 := by
  have he : E ≤ b ∨ a = 0 := by
    rcases (Arithmetic.zero_le a).eq_or_lt with h | h
    · exact .inr h.symm
    · exact .inl ((le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp h)).trans le)
  rcases he with e | e
  · have t : n^2 ≤ n^4 := by
      have n2 : 1 ≤ n^2 := by rw [sq]; exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
      rw [pow_four_eq_sq_sq,sq (n^2)]
      exact le_mul_of_one_le_right (Arithmetic.zero_le _) n2
    calc
      _ = 2*n*(a*E)*(4*(n*b)+10*(n*(2*E))) := by unfold residual; grind only
      _ ≤ 2*n*b*(4*(n*b)+10*(n*(2*b))) :=
        times_le (Arithmetic.mul_le_mul_left le)
          (add_le_add_right (Arithmetic.mul_le_mul_left
            (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left e))) _)
      _ = 48*n^2*b^2 := by grind only
      _ ≤ _ := Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left t)
  · rw [e,zero_mul]
    exact Arithmetic.zero_le _

theorem spectral_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*spectralError l b D W E ≤ 560*(2*l)^4*b^2*(W*D) := by
  have p := times_le prec (gap_polynomial_bound (b := b) (D := D) hl)
  have q := residual_bound (one_lt_two.le.trans (motion_size hl).1) le
  have t : W*D*(a*residual (2*l*b) (2*l*(2*E))) ≤ W*D*(48*(2*l)^4*b^2) :=
    Arithmetic.mul_le_mul_left q
  apply le_of_balance (add_le_add p t)
  unfold spectralError
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
