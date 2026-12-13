import BoundedPrimes.FirstOracle
import BoundedPrimes.SecondPredictor

/-! Equation (9) conditional on the separate coding estimates in §5 and the
second design. This proof supplies the first design, both predictors, the
missed edits, all estimates on seeds, and the loss of precision between passes. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X t S n N w M e E B w₁ M₁ : V} {s : V → V → V} {a : ℕ}

lemma precision_budget {H R : V} (base : 2 ≤ H) (ht : t ≤ H) (d : ℕ) :
    t*(2*((2*H^d)*R)) ≤ H^(d+10)*R := by
  have two : (2 : V)*2 ≤ H^2 := by
    rw [sq]
    exact (Arithmetic.mul_le_mul_right base).trans (Arithmetic.mul_le_mul_left base)
  have le : t*(2*2) ≤ H^10 := calc
    _ ≤ H*(H^2) := (Arithmetic.mul_le_mul_right ht).trans (Arithmetic.mul_le_mul_left two)
    _ = H^3 := by rw [pow_succ H 2, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (one_lt_two.le.trans base) (by decide)
  rw [pow_add, mul_comm (H^d)]
  apply le_trans _ (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right le))
  exact le_of_eq (by ac_rfl)

lemma precision_space {H R : V} {d p : ℕ} (base : 2 ≤ H) (small : R ≤ H^p) :
    2*((2*H^d)*(H^(d+10)*R)) ≤ H^(2+d+(d+10+p)) := by
  rw [pow_add H (2+d), pow_add H 2 d, pow_add H (d+10) p,
    ← mul_assoc 2 (2*H^d), ← mul_assoc 2 2]
  have two : (2 : V)*2 ≤ H^2 := by
    rw [sq]
    exact (Arithmetic.mul_le_mul_right base).trans (Arithmetic.mul_le_mul_left base)
  exact (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right two)).trans
    (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left small))

/-- One denominator works for all predicates. The seed oracle is a uniform
existence result. Each actual row family is selected inside the reduction. -/
theorem two_pass_counting (K d : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (room : CountRoom X a) (degrees : 2+d+(d+10+2*firstScale K) ≤ a)
    (base : ceilingLog (log X) ≤ w₁) (wide : w₁ ≤ (K : V)*ceilingLog (log X))
    (hm₁ : Exponential w₁ M₁)
    (positive : 1 ≤ t) (size : t^3 ≤ log X)
    (design : Design n w t e s) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hb : Exponential (n*E) B)
    (short : M ≤ (log X)^a)
    (coding₁ : CodingFor X (X^4*((n+1)*N)) M₁ ((log X)^(d+10)) 2)
    (coding₂ : CodingFor X (predictorSize n N B) M ((log X)^d) 1) :
    ∃ D, 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have high := (first_threshold K big).1
  have one := one_lt_two.le.trans high
  have floor := cutoff_step (c := 0) room.cutoff_le
  have scale : (log X)^(d+10) ≤ X :=
    (short_lt room.pos floor (pow_le_pow_right₀ one
      (show d+10 ≤ a by omega))).le
  obtain ⟨R, pr, small, oracle⟩ :=
    first_seed_oracle K big base wide positive size ht hm₁ scale coding₁
  have pos := mul_pos (pow_pos (lt_of_lt_of_le zero_lt_two high) (d+10)) pr
  refine ⟨_, pos, ?_, ?_⟩
  · rw [pow_add _ (d+10)]
    exact Arithmetic.mul_le_mul_left small
  intro A dA
  obtain ⟨G, H, _, _, reduce⟩ :=
    second_predictor_pass room floor design ht hn hm he hb short A
  obtain ⟨P, dp, hard⟩ := coding₂.source (G := G) (H := H) le_rfl
  obtain ⟨r, est⟩ := reduce P dp _ _ pos oracle
  have space : 2*((2*(log X)^d)*((log X)^(d+10)*R)) < X^(0+1 : ℕ) := by
    rw [pow_one]
    exact short_lt room.pos floor ((precision_space high small).trans
      (pow_le_pow_right₀ one degrees))
  exact ⟨r, est _ space (precision_budget high (cube_lengths positive size).1 d) hard⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
