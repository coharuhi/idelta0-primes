import BoundedPrimes.LocalAnalysis

/-! Conditional reduction of (9) to the grid interpolation and two-event
error estimates of §5, at precisions d and d+10. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X n : V} {C d : ℕ}

def CurveInputs (X : V) (C d : ℕ) : Prop :=
  ∀ s w p K, DecoderScale X C d s w p K → ∀ F : WordField p,
    ∃ loc : V → V, Bounded₁ loc ∧ 𝚺ᴬ₀.DefinableFunction₁ loc ∧
      F.Interpolation X C s w K loc ∧ F.RateBound X C d s w K loc

theorem CurveInputs.coding (h : CurveInputs X C d)
    (large : (decoderThreshold C d : V) ≤ log X)
    (L q : ℕ) (width : decoderWidth d ≤ L) : HasPointCode X C L d q := by
  obtain ⟨s,w,p,K,scale,⟨F⟩⟩ := decoder_scale C d large
  obtain ⟨loc,bl,dl,grid,rate⟩ := h s w p K scale F
  exact scale.point_code F loc grid rate L q width

def curveThreshold (C d : ℕ) := sixThreshold C (decoderWidth (d+10)) d +
  messageFactor C + decoderThreshold C (d+10) + decoderThreshold C d

theorem section_six_from_curves (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) (first : CurveInputs X C (d+10)) (second : CurveInputs X C d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have total : (sixThreshold C (decoderWidth (d+10)) d : V) +
      (messageFactor C : V) + (decoderThreshold C (d+10) : V) + (decoderThreshold C d : V)
        ≤ log X := by simpa only [curveThreshold, Nat.cast_add] using large
  have left := le_trans le_self_add total
  have base := le_trans le_self_add left
  exact section_six_from_pointwise C (decoderWidth (d+10)) d hc (le_trans le_self_add base)
    (le_trans le_add_self base) length
    (first.coding (le_trans le_add_self left) _ _ le_rfl)
    (second.coding (le_trans le_add_self total) _ _ (by unfold decoderWidth fieldExponent; omega))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
