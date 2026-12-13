import BoundedPrimes.SectionSixCurves
import BoundedPrimes.TotalRules

/-! The two error events on unanchored curves, including the bounded formulas for counting them. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def Miss (f : V → V) (G H : V → Prop) (w m P K n D y q : V) : Prop :=
  ∃ a < K, F.Restriction f w m P K n y q a ∧ ¬ F.Score G H w m P K n D y q a

def Rival (f : V → V) (G H : V → Prop) (w m P K n D y q c : V) : Prop :=
  ∃ a < K, F.Restriction f w m P K n y q a ∧ F.Competitor G H w m P K n D y q a c

lemma error_formulas (R S : V → V → Prop) [𝚺ᴬ₀.DefinableRel R] [𝚺ᴬ₀.DefinableRel S]
    (w K n : V) :
    𝚺ᴬ₀.DefinablePred (fun q => ∃ a < K, R q a ∧ ¬ S q a) ∧
    𝚺ᴬ₀.DefinableRel (fun q c => ∃ a < K, R q a ∧ ∃ e < K,
      e ≠ a ∧ S q e ∧ F.Common w K n a e c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor <;> definability

lemma fix_test (T : V → V → V → V → Prop) [𝚺ᴬ₀.DefinableRel₄ T] (j y : V) :
    𝚺ᴬ₀.DefinableRel (fun q e => T j y q e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem parts_defined (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (f : V → V) [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    (G H : V → V → Prop) [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] (w m P K n D y j : V) :
    𝚺ᴬ₀.DefinablePred (F.Miss f (G j) (H j) w m P K n D y) ∧
    𝚺ᴬ₀.DefinableRel (F.Rival f (G j) (H j) w m P K n D y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ds := F.score_formula room short G H w m P K n D
  have dS : 𝚺ᴬ₀.DefinableRel (fun q e => F.Score (G j) (H j) w m P K n D y q e) :=
    fix_test (fun j y q e => F.Score (G j) (H j) w m P K n D y q e) j y
  have dR : 𝚺ᴬ₀.DefinableRel (fun q a => F.Restriction f w m P K n y q a) := by definability
  exact F.error_formulas w K n (R := fun q a => F.Restriction f w m P K n y q a)
    (S := fun q e => F.Score (G j) (H j) w m P K n D y q e)

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
