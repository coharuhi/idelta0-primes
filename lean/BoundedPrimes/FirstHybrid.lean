import BoundedPrimes.Earlier

/-!
Interface to the first generator pass. For each stage and suffix, failure
at integer scale W produces a genuine subcube discrepancy. This does
not assume the existence or the hardness of a particular message.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w n : V}

def FirstHybrid (X w n k Q e : V) (a : ℕ) (P A : V → Prop) : Prop :=
  ∃ B z S N M, InitialPass X k Q n w e B z S N a ∧ M ≤ S ∧ Exponential w M ∧
    ∃ T : V → V → V,
      HybridTrees (wordSets k Q w B z) P A n w N M S T ∧
      (∀ y < N, T y 1 = S * truthBit (A y)) ∧
      ∀ j < n, ∀ y < N, ∃ y₀ < N, ∃ y₁ < N,
        Force n j y y₀ False ∧ Force n j y y₁ True ∧
        ∀ W ≤ X, HybridFailure N S W T j y y₀ y₁ →
          WitnessFixing (wordSets k Q w B z) P A n w (w*Q) N M S W j y y₀ y₁

/-- Everything up to the outside fixing in §6.1 for the first pass.
The signed inequality is strict on both sides at the same scale. -/
theorem first_hybrid_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X)
    (P A : V → Prop) [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A] :
    FirstHybrid X w n (firstBits K : V) (firstAlphabet K : V)
      (ceilingLog (log X)/4) (2*firstScale K) P A := by
  obtain ⟨B, z, S, N, h⟩ := initial_pass K big base wide hn size
  have := h.design.bounded
  have := h.design.formula
  obtain ⟨M, le, hm, T, trees⟩ := h.hybrids P A
  refine ⟨B, z, S, N, M, h, le, hm, T, trees, fun _ hy => trees.start h.output hy, ?_⟩
  intro j hj y hy
  obtain ⟨y₀, ⟨l₀, f₀⟩, _⟩ := force_exists h.output j y False
  obtain ⟨y₁, ⟨l₁, f₁⟩, _⟩ := force_exists h.output j y True
  refine ⟨y₀, l₀, y₁, l₁, f₀, f₁, ?_⟩
  intro W scale
  exact trees.failure h.design h.room (first_extra_cutoff K big)
    h.seed hm le h.short scale hj hy l₀ l₁

end FFL.FirstOrder.Arithmetic.BoundedPrimes
