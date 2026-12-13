import BoundedPrimes.GridSizes

/-! A standard cutoff for the decoder. The field size is p, the random choice
of two vectors has size p^64, and the two vectors plus one value use p^65. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w p K s : V} {d C : ℕ}

def fieldExponent (d : ℕ) := 2*d+20
def fieldUpper (d : ℕ) := 2*(2*fieldExponent d)
def decoderCount (d : ℕ) := 12 + fieldUpper d * 65
def decoderWidth (d : ℕ) := 33*(2*fieldExponent d)
def decoderFloor (d : ℕ) := 64+124*(2*124+4)+2*fieldExponent d
def decoderThreshold (C d : ℕ) := fieldThreshold (fieldExponent d) +
  2^decoderFloor d + ((messageFactor C+1)^2+1) + cutoff (decoderCount d) 1

structure DecoderScale (X : V) (C d : ℕ) (s w p K : V) : Prop where
  high : 1 < log X
  room : CountRoom X (decoderCount d)
  grid : GridSide (log X) s
  capacity : (messageLength X C+1)*messageLength X C < s^32
  width : Pow2 w
  low : (fieldExponent d : V)*ceilingLog (log X) ≤ w
  upper : w ≤ ((2*fieldExponent d : ℕ) : V)*ceilingLog (log X)
  alphabet : Exponential w p
  lower : (log X)^(fieldExponent d) ≤ p
  short : p^65 ≤ (log X)^(decoderCount d)
  bits : 1 ≤ w*(curveDegree s+1)
  cube : (w*(curveDegree s+1))^3 ≤ log X
  power : Exponential (w*(curveDegree s+1)) K
  small : K ≤ X

theorem decoder_scale (C d : ℕ) (large : (decoderThreshold C d : V) ≤ log X) :
    ∃ s w p K, DecoderScale X C d s w p K ∧ Nonempty (WordField p) := by
  have large' : (fieldThreshold (fieldExponent d) : V)+((2^decoderFloor d : ℕ) : V)+
      (((messageFactor C : V)+1)^2+1)+(cutoff (decoderCount d) 1 : V) ≤ log X := by
    simpa only [decoderThreshold, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using large
  have big := le_trans le_self_add large'
  have first := le_trans le_self_add big
  have size := le_trans le_self_add first
  have h : (2 : V) ≤ log X := le_trans (show (2 : V) ≤ (fieldThreshold (fieldExponent d) : V)
    from by simp [fieldThreshold]) size
  have high := one_lt_two.trans_le h
  have room : CountRoom X (decoderCount d) :=
    ⟨high.trans_le (log_le_self _), le_trans le_add_self large'⟩
  obtain ⟨U, hu, lo, cap⟩ := ceiling_spec high
  have fl := ((standard_power (decoderFloor d)).monotone_le_iff hu).mpr
    (le_trans le_add_self (first.trans lo))
  have floor : (64 : V)+124*(2*124+4)+((2*fieldExponent d : ℕ) : V) ≤ ceilingLog (log X) := by
    simpa only [decoderFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have left := le_trans le_self_add floor
  have poly := (polynomial_lt_power hu 124 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  obtain ⟨w, p, pw, low, upper, hp, lower, bound, field⟩ :=
    decoder_field (fieldExponent d) (by unfold fieldExponent; omega) size
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact upper.trans (Arithmetic.mul_le_mul_right (le_trans le_add_self floor))
  obtain ⟨s, grid⟩ := grid_exists high
  have capacity := grid_capacity (b := messageLength X C) grid
    (succ_le_iff_lt.mp (le_trans le_add_self big)) rfl
  obtain ⟨bits, cube⟩ := grid_vector_bits grid (le_trans le_self_add left) poly pw width
  obtain ⟨_, le, he, _⟩ := log_pos room.pos
  obtain ⟨K, ⟨lk, hk⟩, _⟩ := power_initial_segment he (cube_lengths bits cube).1
  have short : p^65 ≤ (log X)^(decoderCount d) := by
    apply le_trans (pow_le_pow_left₀ (Arithmetic.zero_le _) bound 65)
    rw [← pow_mul]
    exact pow_le_pow_right₀ high.le (Nat.le_add_left _ _)
  exact ⟨s, w, p, K, ⟨high, room, grid, capacity, pw, low, upper, hp, lower, short,
    bits, cube, hk, lk.trans le⟩, field⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
