import BoundedPrimes.UniqueRestriction
import BoundedPrimes.Interpolation

/-! The two numerical inequalities needed at one location. The rival estimate refers to a single fixed polynomial. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def ListBound (X : V) (d : ℕ) (s w K : V) : Prop :=
  ∀ (G H : V → Prop), 𝚺ᴬ₀.DefinablePred G → 𝚺ᴬ₀.DefinablePred H →
    ∀ y q a, a < K →
    tally (p-1) (fun t => F.Competitor G H w 32 (p^32) K (curveDegree s+1)
      (4*(log X)^d) y q a (1+t)) ≤ 2*curveDegree s*(4*(log X)^d)^2

def MissBound (X : V) (d : ℕ) (s w K : V) : Prop :=
  ∀ (f : V → V), Bounded₁ f → 𝚺ᴬ₀.DefinableFunction₁ f → (∀ x < p^32, f x < p) →
    ∀ (G H : V → Prop), 𝚺ᴬ₀.DefinablePred G → 𝚺ᴬ₀.DefinablePred H →
    Advantage (F.Encoded f (p^32)) G H (p^33) ((log X)^d) 1 →
    ∀ y, (p-1)*tally (p^32*p^32)
      (F.Miss f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y) ≤
      p^32*p^32*(8*(4*(log X)^d)^2)

end WordField

theorem DecoderScale.rivals (S : DecoderScale X C d s w p K) (F : WordField p)
    (lists : F.ListBound X d s w K) (f : V → V) (small : ∀ x < p^32, f x < p)
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H]
    (dr : 𝚺ᴬ₀.DefinableRel (F.Rival f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y))
    (existsTrue : ∀ q < p^32*p^32, ∃ a < K, F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a) :
    (p-1)*tally (p^32*p^32) (fun q =>
      F.Rival f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q 1) ≤
        p^32*p^32*(2*curveDegree s*(4*(log X)^d)^2) := by
  apply F.rival_average S.alphabet S.point_power S.power S.room S.test_short
    S.sample_brief S.tail_brief f G H dr
  intro q hq
  obtain ⟨a,ha,ra⟩ := existsTrue q hq
  apply le_trans _ (lists G H inferInstance inferInstance y q a ha)
  apply le_of_eq
  congr 1
  funext t
  apply propext
  constructor
  · rintro ⟨b,hb,rb,hit⟩
    have := S.restriction_unique F small ha hb ra rb
    subst b
    exact hit
  · exact fun hit => ⟨a,ha,ra,hit⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
