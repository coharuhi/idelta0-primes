import BoundedPrimes.FirstSizes

/-!
Section 3, first design, with the constants in (3). The threshold
depends on the external integer K alone. Inside the model the only
hypotheses are the size range, including the lower bound on log X.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def firstBits (K : ℕ) := (K+2)*(4*2)
def firstAlphabet (K : ℕ) := 2 ^ firstBits K
def firstScale (K : ℕ) := K * firstAlphabet K

def firstFloor (K : ℕ) := 4 + 4*(2*4+4) + 2*(firstBits K * K)
def firstThreshold (K : ℕ) := 2 + 2 ^ firstFloor K + cutoff (2*firstScale K) 1

variable {X w n H L U : V}

lemma first_floor (K : ℕ) (hu : Exponential L U) (le : (firstFloor K : V) ≤ L) :
    4 ≤ L ∧ L^4 ≤ U ∧ 2*((firstBits K : V)*(K : V)) ≤ L := by
  have b : (4 : V) + 4*(2*4+4) + 2*((firstBits K : V)*(K : V)) ≤ L := by
    simpa only [firstFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using le
  have s := le_trans le_self_add b
  refine ⟨le_trans le_self_add s, ?_, le_trans le_add_self b⟩
  apply le_of_lt (polynomial_lt_power hu 4 (by decide) _)
  simpa only [Nat.cast_ofNat] using le_trans le_add_self s

lemma first_threshold (K : ℕ) (big : (firstThreshold K : V) ≤ log X) :
    2 ≤ log X ∧ CountRoom X (2*firstScale K) ∧
    ∃ U, Exponential (ceilingLog (log X)) U ∧ log X ≤ U ∧ U ≤ 2*log X ∧
      (firstFloor K : V) ≤ ceilingLog (log X) := by
  have h : (2 : V) + ((2 ^ firstFloor K : ℕ) : V) + (cutoff (2*firstScale K) 1 : V) ≤ log X := by
    simpa only [firstThreshold, Nat.cast_add, Nat.cast_ofNat] using big
  have hH : 2 ≤ log X := le_trans le_self_add (le_trans le_self_add h)
  have gt := lt_of_lt_of_le one_lt_two hH
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec gt
  have fl : ((2 ^ firstFloor K : ℕ) : V) ≤ U :=
    le_trans le_add_self (le_trans le_self_add (h.trans low))
  exact ⟨hH, ⟨lt_of_lt_of_le gt (log_le_self _), le_trans le_add_self h⟩,
    U, hu, low, cap, ((standard_power (firstFloor K)).monotone_le_iff hu).mpr fl⟩

/-- The first design exists for n³ ≤ H and L ≤ w ≤ K L, with H = log X,
L = ceilingLog H and e = L/4. The list code is below X, the seed space
is short and the cube of the table size is at most H². -/
theorem first_design (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    CountRoom X (2*firstScale K) ∧
    FirstSizes X (ceilingLog (log X)) n w (firstBits K : V) (firstAlphabet K : V)
      (ceilingLog (log X)/4) (firstScale K) := by
  obtain ⟨hH, room, U, hu, low, cap, fl⟩ := first_threshold K big
  obtain ⟨large, fourth, small⟩ := first_floor K hu fl
  have bits : (firstBits K : V) = ((K : V)+2)*(4*2) := by
    simp only [firstBits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have scale : (firstScale K : V) = (K : V)*(firstAlphabet K : V) :=
    Nat.cast_mul _ _
  exact ⟨room, first_at_ceiling room hH hu low cap large fourth small bits
    (standard_power (firstBits K)) scale base wide rfl hn size⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
