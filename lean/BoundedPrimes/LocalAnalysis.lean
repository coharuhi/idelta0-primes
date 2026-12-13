import BoundedPrimes.CurveRecovery
import BoundedPrimes.CharacterCorrelation

/-! The remaining §5 inputs at fixed parameters. The encoder is chosen before
the predictor. The candidate search has already been constructed. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p X s w K : V} {C d : ℕ}

namespace WordField

variable (F : WordField p)

def Encoded (f : V → V) (P u : V) : Prop := F.charBit (f (u%P)) (u/P) = 1

instance encoded_defined (f : V → V) [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f] (P : V) :
    𝚺ᴬ₀.DefinablePred (F.Encoded f P) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Encoded
  definability

def Interpolation (X : V) (C : ℕ) (s w K : V) (loc : V → V) : Prop :=
  ∀ B, Exponential (messageLength X C) B →
    ∀ Y : V → V → Prop, 𝚺ᴬ₀.DefinableRel Y → WordTable Y B (messageLength X C) →
      ∃ f : V → V, Bounded₁ f ∧ 𝚺ᴬ₀.DefinableFunction₁ f ∧
        F.Interpolates loc f Y w 32 (p^32) K (curveDegree s+1) (messageLength X C)

def RateBound (X : V) (C d : ℕ) (s w K : V) (loc : V → V) : Prop :=
  ∀ (f : V → V) (Y : V → V → Prop), Bounded₁ f → 𝚺ᴬ₀.DefinableFunction₁ f →
    F.Interpolates loc f Y w 32 (p^32) K (curveDegree s+1) (messageLength X C) →
    ∀ (G H : V → V → Prop), 𝚺ᴬ₀.DefinableRel G → 𝚺ᴬ₀.DefinableRel H → ∀ j,
      Advantage (F.Encoded f (p^32)) (G j) (H j) (p^33) ((log X)^d) 1 →
      F.FailureRate loc f G H X w 32 (p^32) K (curveDegree s+1) (4*(log X)^d)
        (messageLength X C) j

end WordField

lemma DecoderScale.test_short (S : DecoderScale X C d s w p K) :
    testSize p ≤ (log X)^(decoderCount d) := by
  have e : p*p ≤ p^65 := by
    rw [← sq]
    exact pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos) (by decide)
  exact (Arithmetic.mul_le_mul_left (sub_le_self p 1)).trans (e.trans S.short)

theorem DecoderScale.point_code (S : DecoderScale X C d s w p K) (F : WordField p)
    (loc : V → V) [Bounded₁ loc] [𝚺ᴬ₀.DefinableFunction₁ loc]
    (grid : F.Interpolation X C s w K loc) (error : F.RateBound X C d s w K loc)
    (L q : ℕ) (width : decoderWidth d ≤ L) : HasPointCode X C L d q := by
  obtain ⟨low, high, power⟩ := S.input_width
  have upper := high.trans (Arithmetic.mul_le_mul_right (Nat.cast_le.mpr width))
  have hP : Exponential (w*32) (p^32) := by simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32
  have sample : p^32*p^32 ≤ (log X)^(decoderCount d) := by
    rw [← pow_add]
    exact S.sample_short.2
  have key : p^32*p^32*p ≤ X := by
    rw [← pow_add, ← pow_succ]
    exact S.key_small.le
  refine ⟨_, _, low, upper, power, ?_⟩
  intro G H dG dH
  let T := F.Candidate G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d)
  have dT : 𝚺ᴬ₀.DefinableRel₄ T := F.candidate_formula S.room S.test_short G H _ _ _ _ _ _
  refine ⟨decoderCount d, fun j h i a => T j h (loc i) a, F.OutputOne w K (curveDegree s+1),
    Nat.le_add_right _ _, S.room, WordField.locate_test T loc, inferInstance, ?_⟩
  intro B hB Y dY table
  obtain ⟨f, bf, df, interp⟩ := grid B hB Y dY table
  refine ⟨F.Encoded f (p^32), inferInstance, ?_⟩
  intro j _ adv
  exact F.curve_recovery S.alphabet hP S.power S.room S.test_short sample key S.small interp
    (error f Y bf df interp G H dG dH j adv)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
