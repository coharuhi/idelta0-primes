import BoundedPrimes.TwoPass
import BoundedPrimes.CubicSizes

/-! Limit the two predictor spaces by fixed powers of X. The position y in
an n-bit test ranges below N. Cubic rows need only E = 16 table bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X n N U V' M W k : V} {C : ℕ}

theorem CodingFor.shrink (h : CodingFor X U M W k) (le : V' ≤ U) :
    CodingFor X V' M W k := fun c hc => h c (hc.trans le)

lemma output_power (pos : 0 < X) (size : n ≤ (C : V)*log X) :
    ∃ N, Exponential n N ∧ N ≤ X^C := by
  obtain ⟨b, lb, hb, _⟩ := log_pos pos
  obtain ⟨N, ⟨ln, hn⟩, _⟩ := power_initial_segment (power_scale hb C) (show n ≤ log X*(C : V) by rwa [mul_comm])
  exact ⟨N, hn, ln.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lb _)⟩

lemma batch_size (hn : Exponential n N) (le : N ≤ X^C) :
    X^4*((n+1)*N) ≤ X^(4+C*2) := by
  rw [pow_add X 4, pow_mul, sq]
  exact Arithmetic.mul_le_mul_left (times_le ((succ_le_iff_lt.mpr hn.lt).trans le) le)

lemma full_size (hn : Exponential n N) (le : N ≤ X^C) :
    predictorSize n N (N^16) ≤ X^(C*19) := by
  calc
    _ ≤ N*(N*(N*N^16)) :=
      Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hn.lt.le))
    _ = N^19 := by
      rw [pow_succ N 18, pow_succ N 17, pow_succ N 16]
      ac_rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Arithmetic.zero_le _) le _

lemma four_bits : Exponential (4 : V) ((16 : ℕ) : V) := by
  have h := standard_power (V := V) 4
  rw [show (2^4 : ℕ) = 16 from rfl, Nat.cast_ofNat] at h
  exact h

/-- Two instances of §5, one for each precision. Widths can be different. -/
def LocalCodes (X : V) (C K d : ℕ) : Prop :=
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X^(4+C*2)) M ((log X)^(d+10)) 2) ∧
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X^(C*19)) M ((log X)^d) 1)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
