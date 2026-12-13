import BoundedPrimes.LocalBounds

/-! Conditional proof of (9) from just the two local numerical estimates, including the constructed encoder. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s n : V} {d C : ℕ}

lemma tail_positive (hp : 1 < p) : 0 < p-1 := by
  apply (add_lt_add_iff_right (1 : V)).mp
  rwa [zero_add, sub_add_self_of_le hp.le]

theorem DecoderScale.rate (S : DecoderScale X C d s w p K) (F : WordField p)
    (miss : F.MissBound X d s w K) (lists : F.ListBound X d s w K) (loc : V → V) :
    F.RateBound X C d s w K loc := by
  intro f Y bf df table G H dG dH j adv i hi
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let y := loc i
  have g : 𝚺ᴬ₀.DefinablePred (fun x => G j x) := by definability
  have h : 𝚺ᴬ₀.DefinablePred (fun x => H j x) := by definability
  have failed := F.failure_formula S.room S.test_short f G H w 32 (p^32) K
    (curveDegree s+1) (4*(log X)^d)
  have dy : 𝚺ᴬ₀.DefinablePred (fun z =>
      F.Failure f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) j y z) := by definability
  obtain ⟨dm,dr⟩ := F.parts_defined S.room S.test_short f G H w 32 (p^32) K
    (curveDegree s+1) (4*(log X)^d) y j
  refine ⟨_,S.sample_brief.choose_count (fun z =>
    F.Failure f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) j y z),?_⟩
  exact combine_errors (tail_positive F.closed.size) S.rate_room
    (F.failure_union S.alphabet S.point_power S.sample_brief f G H dm dr)
    (miss f bf df table.1 _ _ g h adv y)
    (S.rivals F lists f table.1 _ _ dr (table.2.2.2 i hi))

def LocalBounds (X : V) (C d : ℕ) : Prop :=
  ∀ s w p K, DecoderScale X C d s w p K → ∀ F : WordField p,
    F.MissBound X d s w K ∧ F.ListBound X d s w K

theorem LocalBounds.curves (h : LocalBounds X C d) : CurveInputs X C d := by
  intro s w p K S F
  obtain ⟨miss,lists⟩ := h s w p K S F
  exact ⟨gridLocation s p 32,inferInstance,inferInstance,S.interpolation F,S.rate F miss lists _⟩

theorem section_six_from_bounds (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) (first : LocalBounds X C (d+10)) (second : LocalBounds X C d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r :=
  section_six_from_curves C d hc large length first.curves second.curves

end FFL.FirstOrder.Arithmetic.BoundedPrimes
