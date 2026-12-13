import BoundedPrimes.DescriptionBounds

/-! Section 6 reduced to the two local coding inputs. All sizes other than
those for the codes are now supplied by the proof, with a standard cutoff. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X n : V}

def sixFloor (C K : ℕ) := 2 + 124*(2*124+4) + C + K
def sixDegree (K d : ℕ) := 2+d+(d+10+2*firstScale K) + 2*K
def sixThreshold (C K d : ℕ) :=
  firstThreshold K + 2^sixFloor C K + cutoff (sixDegree K d) 1

theorem six_sizes (C K d : ℕ) (large : (sixThreshold C K d : V) ≤ log X) :
    (firstThreshold K : V) ≤ log X ∧ CountRoom X (sixDegree K d) ∧
    2 ≤ ceilingLog (log X) ∧ (124 : V)*(2*124+4) ≤ ceilingLog (log X) ∧
    (C : V) ≤ ceilingLog (log X) ∧ (K : V) ≤ ceilingLog (log X) := by
  have large' : (firstThreshold K : V) + ((2^sixFloor C K : ℕ) : V) +
      (cutoff (sixDegree K d) 1 : V) ≤ log X := by
    simpa only [sixThreshold, Nat.cast_add] using large
  have big := le_trans le_self_add large'
  have first := le_trans le_self_add big
  obtain ⟨_, room, U, hu, low, _⟩ := first_threshold K first
  have fl := ((standard_power (sixFloor C K)).monotone_le_iff hu).mpr
    (le_trans le_add_self (big.trans low))
  have fl' : (2 : V)+124*(2*124+4)+(C : V)+(K : V) ≤ ceilingLog (log X) := by
    simpa only [sixFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have both := le_trans le_self_add fl'
  have left := le_trans le_self_add both
  exact ⟨first, ⟨room.large, le_trans le_add_self large'⟩, le_trans le_self_add left,
    le_trans le_add_self left, le_trans le_add_self both, le_trans le_add_self fl'⟩

/-- Equation (9), in arbitrary models, assuming the per-bit input from §5.
D is chosen before A. The same r supplies all suffix values and all tree nodes. -/
theorem section_six (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X) (length : n ≤ (C : V)*log X)
    (codes : LocalCodes X C K d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  obtain ⟨big, room, base, floor, cl, kl⟩ := six_sizes C K d large
  obtain ⟨⟨w₁, M₁, l₁, u₁, hm₁, code₁⟩, w, M, l, u, hm, code₂⟩ := codes
  obtain ⟨N, hn, bound⟩ := output_power room.pos length
  obtain ⟨high, _, U, hu, _, cap, _⟩ := first_threshold K big
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact u.trans (Arithmetic.mul_le_mul_right kl)
  have short : M ≤ (log X)^(sixDegree K d) := by
    obtain ⟨M', hm', small⟩ := scaled_length hu cap high K
      (show w ≤ ceilingLog (log X)*(K : V) by rwa [mul_comm])
    rw [hm'.uniq hm] at small
    exact small.trans (pow_le_pow_right₀ (one_lt_two.le.trans high) (Nat.le_add_left _ _))
  have hc' : (1 : V) ≤ (C : V) := by simpa using (Nat.cast_le (α := V)).mpr hc
  obtain ⟨B, _, _, positive, size, design⟩ := second_design room hm short
    (lt_of_lt_of_le one_lt_two high) floor base hc' cl width length (one_lt_two.le.trans (base.trans l))
  obtain ⟨b, _, hb, _⟩ := log_pos room.pos
  obtain ⟨S, ⟨_, ht⟩, _⟩ := power_initial_segment hb (cube_lengths positive size).1
  obtain ⟨D, pd, small, all⟩ := two_pass_counting K d big room (Nat.le_add_right _ _)
    l₁ u₁ hm₁ positive size design ht hn hm four_bits (power_scale hn 16) short
    (code₁.shrink (batch_size hn bound)) (code₂.shrink (full_size hn bound))
  exact ⟨N, D, hn, bound, pd, small, all⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
