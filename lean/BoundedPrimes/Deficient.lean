import BoundedPrimes.TrueEvent
import BoundedPrimes.ScoreGap

/-! A true polynomial that fails the actual test gives a deficient row for the shifted score. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma compose_row {x : V → V → V} {f : V → V} (dx : DefinableBoundedFunction₂ x)
    (df : DefinableBoundedFunction₁ f) (q : V) :
    DefinableBoundedFunction₁ (fun t => f (x q t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have := df.1
  have := df.2
  definability

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


theorem deficient (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (l : Brief p)
    {f : V → V} [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f] (small : ∀ i < P, f i < p)
    {x : V → V → V} (hx : F.Samples w m P y x) (dx : DefinableBoundedFunction₂ x)
    {G H : V → Prop} [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H]
    {u : V → V} (du : DefinableBoundedFunction₁ u)
    (shift : Shifted p P (Select (F.Encoded f P) G H) (Select (F.Encoded f P) H G) u)
    (high : D*(P*p)+2*(P*p) ≤ D*total P u)
    (miss : F.Miss f G H w m P K n D y q) :
    D*(P*total (p-1) (fun t => u (x q t)))+(p-1)*(P*p) ≤ D*((p-1)*total P u) := by
  obtain ⟨a,_,ra,fail⟩ := miss
  have sum := sum_shift (l.mono (sub_le_self p 1))
    (compose_row dx (votes_defined l P (A := Select (F.Encoded f P) G H) inferInstance) q)
    (compose_row dx (votes_defined l P (A := Select (F.Encoded f P) H G) inferInstance) q)
    (compose_row dx du q) (fun t _ => shift (x q t))
  apply score_deficit sum _ high
  apply le_of_not_ge
  intro h
  exact fail ⟨_,_,F.event_tally hp hP hK small hx dx ra l G H,
    F.event_tally hp hP hK small hx dx ra l H G,h⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
