import BoundedPrimes.Generator

/-! Exact seed trees for all the tests in the first generator pass.
All stages and suffix words use one bounded-definable function T.
The predicate P may be any fixed bounded-definable bit function.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q e B z n w N M S j y : V}
variable {s : V → V → V} {P A : V → Prop} {T : V → V → V}

structure HybridTrees (s : V → V → V) (P A : V → Prop)
    (n w N M S : V) (T : V → V → V) : Prop where
  bounded : Bounded₂ T
  formula : 𝚺ᴬ₀.DefinableFunction₂ T
  nodes : ∀ j ≤ n, ∀ y < N,
    (∀ z, 0 < z → z < 2*S → T (j*N+y) z ≤ S) ∧
    (∀ r < S, T (j*N+y) (S+r) = S * truthBit (SeedTest s P A n w N M j y r)) ∧
    AverageTree S 0 (T (j*N+y)) ∧
    CountOf S (SeedTest s P A n w N M j y) (T (j*N+y) 1)

theorem hybrid_trees [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (room : CountRoom X a) (hs : Exponential (w*Q) S)
    (short : S ≤ (log X)^a) (M : V) :
    ∃ T : V → V → V, HybridTrees s P A n w N M S T := by
  let F := SeedFamily s P A n w N M
  obtain ⟨T, b, d, h⟩ := seed_trees F ((n+1)*N) hs room.pos
    (cutoff_step (c := 0) room.cutoff_le) short
  refine ⟨T, b, d, ?_⟩
  intro j hj y hy
  have lt : j*N+y < (n+1)*N := by
    simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
  have eq (r : V) : F (j*N+y) r ↔ SeedTest s P A n w N M j y r := by
    unfold F SeedFamily
    rw [div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy]
  obtain ⟨bound, leaf, tree, count⟩ := h _ lt
  refine ⟨bound, ?_, tree, count.congr ?_⟩
  · intro r hr
    by_cases hit : F (j*N+y) r
    · simp [truthBit, (eq r).mp hit, (leaf r hr).1 hit]
    · simp [truthBit, mt (eq r).mpr hit, (leaf r hr).2 hit]
  · intro r _
    exact congrArg truthBit (propext (eq r))

theorem HybridTrees.start [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [𝚺ᴬ₀.DefinablePred P] (trees : HybridTrees s P A n w N M S T)
    (hn : Exponential n N) (hy : y < N) : T y 1 = S * truthBit (A y) := by
  have count := (trees.nodes 0 (Arithmetic.zero_le n) y hy).2.2.2
  rw [zero_mul, zero_add] at count
  exact (Sums.congr count (g := fun _ => truthBit (A y))
    (fun r _ => congrArg truthBit (propext (seed_test_zero hn hy w M r)))).unique
      (sum_constant S _)

theorem InitialPass.hybrids (h : InitialPass X k Q n w e B z S N a)
    (P A : V → Prop) [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A] :
    ∃ M ≤ S, Exponential w M ∧ ∃ T : V → V → V,
      HybridTrees (wordSets k Q w B z) P A n w N M S T := by
  have := h.design.bounded
  have := h.design.formula
  obtain ⟨M, l, hm⟩ := h.masks
  exact ⟨M, l, hm, hybrid_trees h.room h.seed h.short M⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
