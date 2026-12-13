import BoundedPrimes.WordField
import BoundedPrimes.CubicSizes

/-! The field at the decoding scale. All long powers are obtained by restriction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w L H : V}

lemma certificate_size (base : 4 ≤ L) (poly : L^11 ≤ 2*H) (pw : Pow2 w) (width : w ≤ L^2) :
    certBits w ≤ H := by
  have two : (2 : V) ≤ L := (show (2 : V) ≤ 4 from by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 4)).trans base
  have le : w+1 ≤ L^2*L := calc
    _ ≤ w+w := add_le_add_right (pos_iff_one_le.mp pw.pos) _
    _ = w*2 := (mul_two _).symm
    _ ≤ _ := times_le width two
  calc
    certBits w ≤ (L^2*L*L)*(L^2)^3 :=
      times_le (times_le le base) (pow_le_pow_left₀ (Arithmetic.zero_le _) width 3)
    _ = L^10 := by rw [← pow_succ, ← pow_succ, ← pow_mul, ← pow_add]
    _ ≤ H := by
      apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
      apply le_trans (Arithmetic.mul_le_mul_right two)
      rwa [mul_comm, ← pow_succ]

def fieldFloor (a : ℕ) := 4 + 11*(2*11+4) + 2*a
def fieldThreshold (a : ℕ) := 2 + 2^fieldFloor a

theorem decoder_field (a : ℕ) (ha : 1 ≤ a) (large : (fieldThreshold a : V) ≤ log X) :
    ∃ w p, Pow2 w ∧ (a : V)*ceilingLog (log X) ≤ w ∧
      w ≤ ((2*a : ℕ) : V)*ceilingLog (log X) ∧ Exponential w p ∧
      (log X)^a ≤ p ∧ p ≤ (log X)^(2*(2*a)) ∧ Nonempty (WordField p) := by
  have l : (2 : V)+((2^fieldFloor a : ℕ) : V) ≤ log X := by
    simpa only [fieldThreshold, Nat.cast_add, Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log X := le_trans le_self_add l
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor a)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+((2*a : ℕ) : V) ≤ ceilingLog (log X) := by
    simpa only [fieldFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  have a1 : (1 : V) ≤ (a : V) := by simpa using (Nat.cast_le (α := V)).mpr ha
  have one : (1 : V) < 4 := by simp
  have l' : 1 < (a : V)*ceilingLog (log X) :=
    (one.trans_le four).trans_le (le_mul_of_one_le_left (Arithmetic.zero_le _) a1)
  obtain ⟨w, hw, bot, top⟩ := ceiling_spec l'
  have bound : w ≤ ((2*a : ℕ) : V)*ceilingLog (log X) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using top
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact bound.trans (Arithmetic.mul_le_mul_right (le_trans le_add_self floor))
  obtain ⟨p, hp, small⟩ := scaled_length (j := w) hu cap h (2*a) (by rwa [mul_comm])
  have pos : 0 < X := zero_lt_one.trans ((one_lt_two.trans_le h).trans_le (log_le_self _))
  obtain ⟨_, _, hb, _⟩ := log_pos pos
  obtain ⟨A, ⟨_, hA⟩, _⟩ := power_initial_segment hb
    (certificate_size four poly hw.range_pow2 width)
  exact ⟨w, p, hw.range_pow2, bot, bound, hp, (pow_le_pow_left₀ (Arithmetic.zero_le _) low a).trans
    ((power_scale hu a).monotone_le hp (by rwa [mul_comm])), small,
      binary_field hw.range_pow2 hp hA⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
