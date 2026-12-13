import BoundedPrimes.Subtree
import BoundedPrimes.Pointwise

/-! Use a single test on a longer word to obtain simultaneous averaging trees
for a bounded family of predicates. The row number is carried by the high bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X m n L N D W : V}

theorem estimates_oracle (hl : Exponential m L) (hn : Exponential n N)
    (all : ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A (m+n) (L*N) D W r) :
    SeedOracle N (W*D) D L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro F df
  let A := fun u => F (u/N) (u%N)
  have da : 𝚺ᴬ₀.DefinablePred A := by unfold A; definability
  obtain ⟨r, est⟩ := all A da
  have := est.bounded
  have := est.formula
  let p := asTree (hl.add_mul hn) W r
  let T := fun i z => p (branch L i z)
  have d : DefinableBoundedFunction₂ T := by
    unfold T p asTree branch
    definability
  refine ⟨T, d.1, d.2, ?_⟩
  intro i hi
  have row := (est.tree (hl.add_mul hn)).subtree hi hn.range_pow2
  refine ⟨row.bound, ?_, row.tree⟩
  intro y hy
  have l := row.leaf _ hy
  simpa only [A, div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy] using l

/-- Uniform version for §7 and later. Both parameter and leaf lengths
can be nonstandard. The total bit length is charged against C·log X. -/
theorem section_six_uniform (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : m+n ≤ (C : V)*log X)
    (first : HasPointCode X C K (d+10) (4+C*2))
    (second : HasPointCode X C K d (C*19)) :
    ∃ L N D, Exponential m L ∧ Exponential n N ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale K) ∧ SeedOracle N ((log X)^d*D) D L := by
  obtain ⟨B, D, hb, _, pos, small, all⟩ :=
    section_six_from_pointwise C K d hc large big length first second
  obtain ⟨L, ⟨_, hl⟩, _⟩ := power_initial_segment hb (show m ≤ m+n from le_self_add)
  obtain ⟨N, ⟨_, hn⟩, _⟩ := power_initial_segment hb (show n ≤ m+n from le_add_self)
  rw [hb.uniq (hl.add_mul hn)] at all
  exact ⟨L, N, D, hl, hn, pos, small, estimates_oracle hl hn all⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
