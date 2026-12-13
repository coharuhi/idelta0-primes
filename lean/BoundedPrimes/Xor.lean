import BoundedPrimes.Level
import BoundedPrimes.Mask

/-!
For a node of depth d the path has d bits. XOR the path with the top
d bits of a t-bit mask. At the leaves this reads every bit of the mask.
The leading bit which labels the level is kept separate.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {t B z v x y i b : V}

def XorSpec (t z x y : V) : Prop :=
  y < level z ∧ ∀ i < log z, digit i y = 1 ↔
    digit i (z - level z) ≠ digit (t - log z + i) x

theorem xor_exists (t z x : V) : ∃! y, XorSpec t z x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => digit i (z - level z) ≠ digit (t - log z + i) x
  have hp : 𝚺ᴬ₀.DefinablePred P := by unfold P; definability
  exact bit_comprehension (P := P) (level_pow z)

noncomputable def xorPath (t z x : V) := Classical.choose! (xor_exists t z x)

lemma xor_graph (t z x y : V) : y = xorPath t z x ↔ XorSpec t z x y :=
  Classical.choose!_eq_iff_right _

lemma xor_spec (t z x : V) : XorSpec t z x (xorPath t z x) := (xor_graph _ _ _ _).mp rfl

instance xor_definable (t : V) : 𝚺ᴬ₀.DefinableFunction₂ (xorPath t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₃ (fun y z x => XorSpec t z x y) := by
    unfold XorSpec
    definability
  exact d.of_iff (fun _ => xor_graph _ _ _ _)

instance xor_bounded (t : V) : Bounded₂ (xorPath t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (fun z (_ : V) => level z) := by definability
  obtain ⟨u, h⟩ := d.1
  exact ⟨u, fun w => (xor_spec t _ _).1.le.trans (h w)⟩

lemma digit_succ (hi : i < log z) (v : V) : digit (i+1) v = digit i (v/2) := by
  obtain ⟨a, ⟨_, ha⟩, _⟩ := power_initial_segment (level_pow z) hi.le
  rw [digit_eq ha.succ, digit_eq ha, Arithmetic.div_mul]

lemma digit_low (y : V) : digit 0 y = y % 2 := by
  rw [digit_eq Exponential.exponential_zero_one, div_one]

/-- Passing to the parent removes the lowest bit of the masked path. -/
theorem xor_parent (lt : log z < t) (dep : log v = log z + 1)
    (step : v - level v = 2*(z-level z) + b) (hb : b < 2) (x : V) :
    xorPath t v x / 2 = xorPath t z x := by
  apply (xor_graph _ _ _ _).mpr
  have hw : level v = 2*level z := by
    have e := level_pow v
    rw [dep] at e
    exact e.uniq (level_pow z).succ
  constructor
  · have l := (xor_spec t v x).1
    rw [hw, mul_comm] at l
    exact div_lt_of_lt_mul l
  intro i hi
  have l : i+1 < log v := by rw [dep]; exact add_lt_add_left hi _
  rw [← digit_succ hi, (xor_spec t v x).2 _ l, digit_succ hi, step,
    div_mul_add' _ _ hb, dep, sub_succ_add_succ lt i]

lemma xor_low (dep : log v = log z + 1) (step : v - level v = 2*(z-level z) + b)
    (hb : b < 2) (t x : V) :
    xorPath t v x % 2 = 1 ↔ b ≠ digit (t - (log z + 1)) x := by
  have pos : 0 < log v := by rw [dep]; exact (Arithmetic.zero_le _).trans_lt (lt_add_one _)
  rw [← digit_low, (xor_spec t v x).2 _ pos, digit_low, step,
    mod_mul_add' _ _ zero_lt_two, mod_eq_self_of_lt hb, dep, add_zero]

noncomputable def xorNode (t z x : V) := level z + xorPath t z x

lemma xor_range (t z x : V) : xorNode t z x < 2 * level z := by
  rw [two_mul]
  exact add_lt_add_right (xor_spec t z x).1 _

lemma xor_children (hz : 0 < z) (lt : log z < t) (x : V) :
    (xorNode t (2*z) x = 2*xorNode t z x ∧ xorNode t (2*z+1) x = 2*xorNode t z x + 1) ∨
    (xorNode t (2*z) x = 2*xorNode t z x + 1 ∧ xorNode t (2*z+1) x = 2*xorNode t z x) := by
  have dl := log_two_mul_of_pos hz
  have dr := log_two_mul_add_one_of_pos hz
  have ge := (level_spec hz).1
  have l : 2*z - level (2*z) = 2*(z-level z) + 0 := by
    rw [add_zero, level_left hz, Arithmetic.mul_sub ge]
  have r : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  have lowL := xor_low dl l zero_lt_two t x
  have lowR := xor_low dr r one_lt_two t x
  have eL := div_add_mod (xorPath t (2*z) x) 2
  have eR := div_add_mod (xorPath t (2*z+1) x) 2
  rw [xor_parent lt dl l zero_lt_two] at eL
  rw [xor_parent lt dr r one_lt_two] at eR
  unfold xorNode
  rw [level_left hz, level_right hz, mul_add, ← eL, ← eR]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (t - (log z+1)) x) with h | h
  · have m := mod_two_not_one_iff.mp (fun eq => lowL.mp eq h.symm)
    have m' := lowR.mpr (by rw [h]; exact one_ne_zero)
    left
    rw [m, m', add_zero, add_assoc]
    exact ⟨rfl, rfl⟩
  · have m := lowL.mpr (by rw [h]; exact zero_ne_one)
    have m' := mod_two_not_one_iff.mp (fun eq => lowR.mp eq h.symm)
    right
    rw [m, m', add_zero, add_assoc]
    exact ⟨rfl, rfl⟩

theorem xor_tree_mask (pow : Exponential t B) (x : V) :
    TreeMask B (fun z => xorNode t z x) := by
  have lt (z : V) (hz : z < B) (l : 0 < z) : log z < t :=
    ((level_pow z).monotone_iff pow).mpr (lt_of_le_of_lt (level_spec l).1 hz)
  have lev (z : V) (hz : z < 2*B) : level z ≤ B := by
    rcases (Arithmetic.zero_le z).eq_or_lt with h | h
    · exact (level_pow z).monotone_le pow (by rw [← h, log_zero]; exact Arithmetic.zero_le _)
    · exact ((level_pow z).range_pow2.le_iff_lt_two pow.range_pow2).mpr
        (lt_of_le_of_lt (level_spec h).1 hz)
  refine ⟨?_, fun z hz => lt_of_lt_of_le (xor_range _ _ _) (Arithmetic.mul_le_mul_left (lev _ hz)),
    ?_, fun z hz l => xor_children hz (lt z l hz) x⟩
  · have one : (1 : V) = level 1 := (level_graph _ _).mpr (by simp)
    have s := (xor_spec t 1 x).1
    rw [← one] at s
    have e := le_antisymm (lt_succ_iff_le.mp (by simpa using s : xorPath t 1 x < 0+1))
      (Arithmetic.zero_le _)
    simp [xorNode, ← one, e]
  · intro z hz h
    exact ⟨lt_of_lt_of_le (level_pow z).range_pos le_self_add,
      lt_of_lt_of_le (xor_range _ _ _) ((level_pow z).succ.monotone_le pow
        (succ_le_iff_lt.mpr (lt z h hz)))⟩

/-- XOR of two words, truncated to t bits, read at the corresponding leaf. -/
noncomputable def xorWord (t B y x : V) := xorPath t (B+y) x

theorem xor_bits (pow : Exponential t B) (hy : y < B) (x : V) :
    xorWord t B y x < B ∧ ∀ i < t,
      (digit i (xorWord t B y x) = 1 ↔ digit i y ≠ digit i x) := by
  have l : B+y < 2*B := by rw [two_mul]; exact add_lt_add_right hy _
  have s := xor_spec t (B+y) x
  unfold XorSpec at s
  rw [level_eq pow.range_pow2 le_self_add l,
    log_eq_of_pos (lt_of_lt_of_le pow.range_pos le_self_add) pow le_self_add l] at s
  simpa only [add_sub_self', Arithmetic.sub_self, zero_add, xorWord] using s

end FFL.FirstOrder.Arithmetic.BoundedPrimes
