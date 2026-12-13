import BoundedPrimes.PathTrace

/-! Describe the bits of the three kinds of operands using the current word length. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

lemma binary_choice (ha : a < 2) : a = 0 ∨ a = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_succ_iff_le.mp (ha.trans_eq one_add_one_eq_two.symm))

lemma twice_bits (hb : Exponential l B) (hi : i < l) (x : V) :
    digit i (2*x) = 1 ↔ ∃ j < l, i = j+1 ∧ digit j x = 1 := by
  constructor
  · intro eq
    rcases eq_or_lt_of_le (Arithmetic.zero_le i) with e|pos
    · rw [← e,digit_low,mod_mul_self_right] at eq
      exact (zero_ne_one eq).elim
    have r := sub_add_self_of_le (pos_iff_one_le.mp pos)
    have lt := (sub_le_self i 1).trans_lt hi
    refine ⟨i-1,lt,r.symm,?_⟩
    rw [← r,digit_succ (lt.trans_eq hb.log_eq_of_exp.symm),div_mul_right _ zero_lt_two] at eq
    exact eq
  · rintro ⟨j,hj,rfl,e⟩
    rw [digit_succ (hj.trans_eq hb.log_eq_of_exp.symm),div_mul_right _ zero_lt_two,e]

lemma shifted_bits (hb : Exponential l B) (hi : i < l) (o x : V) :
    digit i (distance o*(2*x)) = 1 ↔ ∃ j < l, i = j+distance o ∧ digit j x = 1 := by
  rcases distance_cases o with e|e
  · rw [e,one_mul,twice_bits hb hi]
  rw [e,twice_bits hb hi]
  constructor
  · rintro ⟨u,hu,iu,bit⟩
    obtain ⟨j,hj,uj,bj⟩ := (twice_bits hb hu x).mp bit
    exact ⟨j,hj,by rw [iu,uj,add_assoc,one_add_one_eq_two],bj⟩
  · rintro ⟨j,hj,ij,bj⟩
    rw [← one_add_one_eq_two,← add_assoc] at ij
    have lt : j+1 < l := (lt_add_one _).trans (ij.symm.trans_lt hi)
    exact ⟨j+1,lt,ij,(twice_bits hb lt x).mpr ⟨j,hj,rfl,bj⟩⟩

lemma unit_bit (i : V) : digit i 1 = 1 ↔ i = 0 := by
  rcases eq_or_lt_of_le (Arithmetic.zero_le i) with e|pos
  · rw [← e,digit_low,mod_eq_self_of_lt one_lt_two]
    simp
  rw [digit_above Exponential.exponential_one_two one_lt_two (pos_iff_one_le.mp pos)]
  simp [pos.ne']

lemma flip_bits (hb : Exponential l B) (hi : i < l) (ho : o < 4) :
    digit i (distance o) = 1 ↔ i = o/2 := by
  have small : o/2 < 2 := div_lt_of_lt_mul (ho.trans_eq (by grind only))
  rw [distance,mod_eq_self_of_lt small]
  rcases binary_choice small with eq|eq
  · rw [eq,add_zero,unit_bit]
  rw [eq,one_add_one_eq_two]
  have bit := twice_bits hb hi 1
  rw [mul_one] at bit
  rw [bit]
  constructor
  · rintro ⟨j,_,e,h⟩
    rwa [(unit_bit j).mp h,zero_add] at e
  · intro e
    exact ⟨0,(Arithmetic.zero_le i).trans_lt hi,by rw [zero_add,e],(unit_bit _).mpr rfl⟩

lemma xor_test (hK : Exponential k K) (hx : x < K) (hi : i < k) (y : V) :
    digit i (fieldAdd K x y) = 1 ↔ (digit i x = 1 ↔ ¬digit i y = 1) := by
  rw [(field_add_spec hK hx y).2 i hi]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a|a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b|b <;>
    simp [a,b]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
