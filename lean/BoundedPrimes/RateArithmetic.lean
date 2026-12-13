import BoundedPrimes.DecoderBounds

/-! Semiring estimates for combining both sources of error at the exact decoder scale. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s h H D R U W T A B : V} {d C : ℕ}

lemma error_coefficient (high : 1 < H) (small : h < H) : 128 + 32*h < H^8 := by
  have two := one_lt_iff_two_le.mp high
  have e : (128 : V) ≤ 64*H :=
    le_trans (show (128 : V) ≤ 64*2 by exact le_of_eq (by grind)) (Arithmetic.mul_le_mul_left two)
  have f : 32*h < 64*H := (mul_lt_mul_of_pos_left small (show (0 : V) < 32 by simpa using (Nat.cast_lt (α := V)).mpr (by decide : 0 < 32))).trans_le
    (Arithmetic.mul_le_mul_right (show (32 : V) ≤ 64 by simpa using (Nat.cast_le (α := V)).mpr (by decide : 32 ≤ 64)))
  have g : (128 : V) ≤ H^7 := le_trans (show (128 : V) ≤ 2^7 by exact le_of_eq (by grind))
    (pow_le_pow_left₀ (Arithmetic.zero_le _) two 7)
  calc
    _ < 64*H + 64*H := add_lt_add_of_le_of_lt e f
    _ = 128*H := by grind
    _ ≤ H^7*H := Arithmetic.mul_le_mul_right g
    _ = H^8 := (pow_succ _ 7).symm

lemma DecoderScale.rate_room (S : DecoderScale X C d s w p K) :
    (log X)^12*(8*(4*(log X)^d)^2+2*curveDegree s*(4*(log X)^d)^2) ≤ p-1 := by
  have pos := zero_lt_one.trans S.high
  have less :
      (log X)^12*(8*(4*(log X)^d)^2+2*curveDegree s*(4*(log X)^d)^2) < p := by
    calc
      _ = ((log X)^d)^2*(log X)^12*(128+32*curveDegree s) := by grind
      _ < ((log X)^d)^2*(log X)^12*(log X)^8 :=
        mul_lt_mul_of_pos_left (error_coefficient S.high S.degree_small)
          (mul_pos (pow_pos (pow_pos pos d) 2) (pow_pos pos 12))
      _ = (log X)^(fieldExponent d) := by
        rw [← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm d]
        rfl
      _ ≤ p := S.lower
  apply (add_le_add_iff_right (1 : V)).mp
  rw [sub_add_self_of_le (pos_iff_one_le.mp S.alphabet.range_pos)]
  exact succ_le_iff_lt.mpr less

lemma combine_errors (nz : 0 < T) (room : H*(A+B) ≤ T) (union : W ≤ U+D)
    (miss : T*U ≤ R*A) (rival : T*D ≤ R*B) : H*W ≤ R := by
  apply (mul_le_mul_iff_right₀ nz).mp
  calc
    _ = H*(T*W) := by ac_rfl
    _ ≤ H*(T*(U+D)) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left union)
    _ = H*(T*U+T*D) := by rw [mul_add T]
    _ ≤ H*(R*A+R*B) := Arithmetic.mul_le_mul_left (add_le_add miss rival)
    _ = H*(A+B)*R := by grind
    _ ≤ T*R := Arithmetic.mul_le_mul_right room

end FFL.FirstOrder.Arithmetic.BoundedPrimes
