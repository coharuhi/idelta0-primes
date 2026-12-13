import BoundedPrimes.DecoderScale
import BoundedPrimes.PolynomialAgreement

/-! Consequences at the exact sizes used by the local decoder. The degree and
coefficient codes can be nonstandard, and key data fit below the outer bound. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w p K s a b : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K)
include S

lemma field_short : p ≤ (log X)^(decoderCount d) := by
  have one := pos_iff_one_le.mp S.alphabet.range_pos
  exact le_trans (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 65)) S.short

lemma grid_small : s < p := by
  have lt : log X < (log X)^(fieldExponent d) := by
    simpa using pow_lt_pow_right₀ S.high (show 1 < fieldExponent d by unfold fieldExponent; omega)
  exact lt_of_le_of_lt S.grid.2.1 (lt.trans_le S.lower)

lemma degree_small : curveDegree s < log X := by
  have le := (cube_lengths S.bits S.cube).1
  exact succ_le_iff_lt.mp (le_trans
    (le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp S.width.pos)) le)

lemma degree_short : curveDegree s ≤ (log X)^(decoderCount d) :=
  S.degree_small.le.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ S.high.le
      (show 1 ≤ decoderCount d by unfold decoderCount; omega))

lemma key_small : p^65 < X := short_lt S.room.pos S.room.cutoff_le S.short

lemma sample_short : 0 < p^64 ∧ p^64 ≤ (log X)^(decoderCount d) :=
  ⟨pow_pos S.alphabet.range_pos 64,
    (pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos) (by decide : 64 ≤ 65)).trans S.short⟩

theorem input_width :
    ceilingLog (log X) ≤ w*33 ∧ w*33 ≤ (decoderWidth d : V)*ceilingLog (log X) ∧
    Exponential (w*33) (p^33) := by
  have a : (1 : V) ≤ (fieldExponent d : V) := by
    simpa using (Nat.cast_le (α := V)).mpr (show 1 ≤ fieldExponent d by unfold fieldExponent; omega)
  have l := le_trans (le_mul_of_one_le_left (Arithmetic.zero_le _) a) S.low
  have h : (1 : V) ≤ 33 := by simp
  refine ⟨l.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) h), ?_, ?_⟩
  · rw [mul_comm, decoderWidth, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact Arithmetic.mul_le_mul_left S.upper
  · simpa only [Nat.cast_ofNat] using power_scale S.alphabet 33

theorem agreement (F : WordField p) (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ curveDegree s, CountOf p (F.Common w K (curveDegree s+1) a b) r :=
  F.polynomial_agreement S.alphabet S.power S.room S.field_short S.degree_short ha hb ne

end DecoderScale

/-- Only the standard lower bound on log X is assumed. -/
theorem decoder_polynomials (C d : ℕ) (large : (decoderThreshold C d : V) ≤ log X) :
    ∃ s w p K, DecoderScale X C d s w p K ∧
      ∃ F : WordField p, ∀ a < K, ∀ b < K, a ≠ b →
        ∃ r ≤ curveDegree s, CountOf p (F.Common w K (curveDegree s+1) a b) r := by
  obtain ⟨s, w, p, K, scale, ⟨F⟩⟩ := decoder_scale C d large
  exact ⟨s, w, p, K, scale, F, fun _ ha _ hb => scale.agreement F ha hb⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
