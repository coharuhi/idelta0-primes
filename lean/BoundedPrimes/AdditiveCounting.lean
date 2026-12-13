import BoundedPrimes.ListBound

/-! Section 6. The encoder, the two error estimates and both decoder passes are proved inside the model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X n : V} {d C : ℕ}

theorem local_bounds (X : V) (C d : ℕ) : LocalBounds X C d :=
  fun _ _ _ _ S F => ⟨S.miss_bound F,S.list_bound F⟩

theorem curve_inputs (X : V) (C d : ℕ) : CurveInputs X C d :=
  (local_bounds X C d).curves

theorem additive_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r :=
  section_six_from_bounds C d hc large length (local_bounds _ _ _) (local_bounds _ _ _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
