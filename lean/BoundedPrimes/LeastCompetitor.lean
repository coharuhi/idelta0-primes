import BoundedPrimes.MissBound

/-! Bounded selection of one competitor at each bad parameter. The least-number principle applies to a single formula. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {K : V} {R : V → V → Prop}

def FirstHit (R : V → V → Prop) (K j a : V) : Prop :=
  (a < K ∧ R j a ∧ ∀ b < a, ¬ R j b) ∨ (a = 0 ∧ ∀ b < K, ¬ R j b)

theorem first_hit_exists (dR : 𝚺ᴬ₀.DefinableRel R) (K j : V) : ∃! a, FirstHit R K j a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun a => R j a) := by definability
  by_cases hit : ∃ a < K, R j a
  · obtain ⟨a,ha,ea⟩ := hit
    obtain ⟨b,hb,minb⟩ := ISigma0.least_number d (x := a) ea
    have lt := lt_of_le_of_lt (le_of_not_gt (fun e => minb a e ea)) ha
    refine ⟨b,.inl ⟨lt,hb,minb⟩,?_⟩
    rintro z (⟨_,hz,minz⟩ | ⟨_,none⟩)
    · exact le_antisymm (le_of_not_gt fun h => minz _ h hb) (le_of_not_gt fun h => minb _ h hz)
    · exact (none b lt hb).elim
  · refine ⟨0,.inr ⟨rfl,fun b hb e => hit ⟨b,hb,e⟩⟩,?_⟩
    rintro z (⟨hz,ez,_⟩ | ⟨eq,_⟩)
    · exact (hit ⟨z,hz,ez⟩).elim
    · exact eq

theorem choose_first_hit (dR : 𝚺ᴬ₀.DefinableRel R) (K : V) :
    ∃ Q : V → V, DefinableBoundedFunction₁ Q ∧
      ∀ j, (∃ a < K, R j a) → Q j < K ∧ R j (Q j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let Q := fun j => Classical.choose! (first_hit_exists dR K j)
  have spec (j z : V) : z = Q j ↔ FirstHit R K j z := Classical.choose!_eq_iff_right _
  have dg : 𝚺ᴬ₀.DefinableRel (fun z j => FirstHit R K j z) := by
    unfold FirstHit
    definability
  refine ⟨Q,⟨⟨&K,?_⟩,dg.of_iff (fun v => spec (v 1) (v 0))⟩,?_⟩
  · intro v
    rcases (spec (v 0) _).mp rfl with ⟨le,_⟩ | ⟨e,_⟩
    · exact le.le
    · simpa using e.le.trans (Arithmetic.zero_le K)
  · rintro j ⟨a,ha,ea⟩
    rcases (spec j _).mp rfl with ⟨lt,e,_⟩ | ⟨_,none⟩
    · exact ⟨lt,e⟩
    · exact (none a ha ea).elim

end FFL.FirstOrder.Arithmetic.BoundedPrimes
