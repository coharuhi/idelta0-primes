import BoundedPrimes.CountFamily
import BoundedPrimes.CurveScore

/-! Uniform bounded definability of the score test. Only the interval of
sample pairs is counted. No count is taken over polynomial candidates. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p X N : V} {d : ℕ}

def Wins (N D : V) (E J : V → V → Prop) (t : V) : Prop :=
  ∃ u v, CountOf N (E t) u ∧ CountOf N (J t) v ∧ D*v+N ≤ D*u

lemma wins_graph (L R : V → V → Prop) [𝚺ᴬ₀.DefinableRel L] [𝚺ᴬ₀.DefinableRel R] (N D : V) :
    𝚺ᴬ₀.DefinablePred (fun t => ∃ u ≤ N, ∃ v ≤ N,
      L t u ∧ R t v ∧ D*v + N ≤ D*u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

lemma wins_formula (room : CountRoom X d) (short : N ≤ (log X)^d) (D : V)
    (E J : V → V → Prop) [𝚺ᴬ₀.DefinableRel E] [𝚺ᴬ₀.DefinableRel J] :
    𝚺ᴬ₀.DefinablePred (Wins N D E J) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let L := fun t u => CountOf N (E t) u
  let R := fun t v => CountOf N (J t) v
  have dl : 𝚺ᴬ₀.DefinableRel L := count_family room short E
  have dr : 𝚺ᴬ₀.DefinableRel R := count_family room short J
  apply (wins_graph L R N D).of_iff
  intro t
  exact ⟨fun ⟨u,v,l,r,h⟩ => ⟨u,count_bit_bound l,v,count_bit_bound r,l,r,h⟩,
    fun ⟨u,_,v,_,l,r,h⟩ => ⟨u,v,l,r,h⟩⟩

lemma unpack_four (A : V → Prop) [𝚺ᴬ₀.DefinablePred A] :
    𝚺ᴬ₀.DefinableRel₄ (fun x y z u => A ⟪⟪x,y⟫,⟪z,u⟫⟫) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

namespace WordField

variable (F : WordField p)

def PackedEvent (G H : V → V → Prop) (w m P K n t i : V) : Prop :=
  F.Event (G (π₁ (π₁ t))) (H (π₁ (π₁ t))) w m P K n
    (π₂ (π₁ t)) (π₁ (π₂ t)) (π₂ (π₂ t)) i

instance packed_event_defined (G H : V → V → Prop)
    [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] (w m P K n : V) :
    𝚺ᴬ₀.DefinableRel (F.PackedEvent G H w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PackedEvent Event testPoint
  definability

theorem score_formula (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (G H : V → V → Prop) [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] (w m P K n D : V) :
    𝚺ᴬ₀.DefinableRel₄ (fun j y q a => F.Score (G j) (H j) w m P K n D y q a) := by
  let A := Wins (testSize p) D (F.PackedEvent G H w m P K n) (F.PackedEvent H G w m P K n)
  have da : 𝚺ᴬ₀.DefinablePred A := wins_formula room short D _ _
  apply (unpack_four A).of_iff
  intro v
  have e (U T : V → V → Prop) :
      F.PackedEvent U T w m P K n ⟪⟪v 0,v 1⟫,⟪v 2,v 3⟫⟫ =
        F.Event (U (v 0)) (T (v 0)) w m P K n (v 1) (v 2) (v 3) := by
    funext j
    simp [PackedEvent]
  simp only [A, Wins, Score, e]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
