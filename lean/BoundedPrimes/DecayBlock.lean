import BoundedPrimes.VarianceStep

/-! A block of 256 contractions halves the positive variance up to the single-step numerator error. No powers of 255 are required. -/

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

lemma block_succ {s t : V} (small : i+1 ≤ 256)
    (ih : (512+2*i)*s ≤ 512*x+2*i*E) (step : 512*t ≤ 510*s+E) :
    (512+2*(i+1))*t ≤ 512*x+2*(i+1)*E := by
  have one : (1 : V) ≤ 512 := le_self_add.trans_eq (show (1 : V)+511 = 512 by grind)
  have m : (512+2*(i+1))*510 ≤ 512*(512+2*i) :=
    le_self_add.trans_eq (show (512+2*(i+1))*510 + (4+4*i) = 512*(512+2*i) by grind only)
  have e : 512+2*(i+1) ≤ 1024 :=
    (add_le_add_right (Arithmetic.mul_le_mul_left small) 512).trans_eq (by grind only)
  apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
  calc
    _ = (512+2*(i+1))*(512*t) := by grind only
    _ ≤ (512+2*(i+1))*(510*s+E) := Arithmetic.mul_le_mul_left step
    _ = (512+2*(i+1))*510*s+(512+2*(i+1))*E := by grind only
    _ ≤ 512*(512+2*i)*s+1024*E :=
      add_le_add (Arithmetic.mul_le_mul_right m) (Arithmetic.mul_le_mul_right e)
    _ = 512*((512+2*i)*s)+1024*E := by grind only
    _ ≤ 512*(512*x+2*i*E)+1024*E := add_le_add_left (Arithmetic.mul_le_mul_left ih) _
    _ = _ := by grind only

theorem decay_block (df : DefinableBoundedFunction₁ f)
    (step : ∀ j < L, 512*f (j+1) ≤ 510*f j+E) (fit : i+256 ≤ L) :
    2*f (i+256) ≤ f i+E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have aux (j : V) (hj : j ≤ 256) : (512+2*j)*f (i+j) ≤ 512*f i+2*j*E := by
    induction j using ISigma0.succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      have lt := succ_le_iff_lt.mp hj
      rw [← add_assoc]
      exact block_succ hj (ih lt.le) (step _ ((add_lt_add_right lt i).trans_le fit))
  have one : (1 : V) ≤ 512 := le_self_add.trans_eq (show (1 : V)+511 = 512 by grind)
  apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
  apply le_of_balance (aux _ le_rfl)
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
