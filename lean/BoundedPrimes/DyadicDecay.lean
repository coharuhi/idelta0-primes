import BoundedPrimes.DecayBlock

/-! Bounded induction on blocks uses only the supplied binary power. The total additive error stays bounded independently of the block count. -/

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

theorem dyadic_decay (df : DefinableBoundedFunction₁ f)
    (step : ∀ j < L, 512*f (j+1) ≤ 510*f j+E) (fit : 256*J ≤ L)
    (hK : Exponential J K) :
    K*f (256*J) ≤ f 0 + K*E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have aux (i : V) (hi : i ≤ J) :
      ∀ z ≤ K, Exponential i z → z*f (256*i) ≤ f 0 + z*E := by
    induction i using ISigma0.succ_induction
    · definability
    case zero =>
      intro z _ h
      rw [Exponential.zero_uniq h,mul_zero,one_mul]
      exact le_self_add
    case succ i ih =>
      intro z hz h
      obtain ⟨v,rfl,hv⟩ := Exponential.exponential_succ.mp h
      have t := ih (succ_le_iff_lt.mp hi).le v (le_trans le_two_mul_left hz) hv
      have bound : 256*i+256 ≤ L := by
        rw [← mul_add_one]
        exact (Arithmetic.mul_le_mul_left hi).trans fit
      have e := decay_block df step bound
      rw [mul_add,mul_one]
      calc
        _ = v*(2*f (256*i+256)) := by grind only
        _ ≤ v*(f (256*i)+E) := Arithmetic.mul_le_mul_left e
        _ = v*f (256*i)+v*E := mul_add _ _ _
        _ ≤ f 0 + v*E + v*E := add_le_add_left t _
        _ = _ := by grind only
  exact aux _ le_rfl _ le_rfl hK

end FFL.FirstOrder.Arithmetic.BoundedPrimes
