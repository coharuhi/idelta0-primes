import BoundedPrimes.LocalGap

/-!
The first implication in §6.1 for exact seed averaging. No distribution
on outside fixings is introduced. One fixing witnesses the signed
discrepancy, and all compatible words are enumerated exactly once.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {S X W t w M n N e j y y₀ y₁ : V}
variable {s T : V → V → V} {P A : V → Prop}

instance seed_test_defined [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A] (n w N M j y : V) :
    𝚺ᴬ₀.DefinablePred (SeedTest s P A n w N M j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SeedTest Hybrid
  definability

def HybridFailure (N S W : V) (T : V → V → V) (j y y₀ y₁ : V) : Prop :=
  Apart (2*S) (2*(W*T ((j+1)*N+y) 1)) (W*T (j*N+y₀) 1 + W*T (j*N+y₁) 1)

def WitnessFixing (s : V → V → V) (P A : V → Prop) (n w t N M S W j y y₀ y₁ : V) : Prop :=
  ∃ m : V → V, Bounded₁ m ∧ 𝚺ᴬ₀.DefinableFunction₁ m ∧
    (∀ i < M, MaskBits (s j) w t S i (m i)) ∧
    (∀ x < S, (∀ i < M, xorWord t S x (m i) < S ∧ Outside (s j) w t x (xorWord t S x (m i))) ∧
      ∀ v < S, Outside (s j) w t x v → ∃! i, i < M ∧ xorWord t S x (m i) = v) ∧
    LocalDiscrepancy t S M m (SeedTest s P A n w N M (j+1) y)
      (SeedTest s P A n w N M j y₀) (SeedTest s P A n w N M j y₁) W

theorem HybridTrees.failure [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (trees : HybridTrees s P A n w N M S T) (design : Design n w t e s)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (ht : Exponential t S) (hm : Exponential w M) (le : M ≤ S)
    (short : S ≤ (log X)^a) (scale : W ≤ X)
    (hj : j < n) (hy : y < N) (h₀ : y₀ < N) (h₁ : y₁ < N)
    (gap : HybridFailure N S W T j y y₀ y₁) :
    WitnessFixing s P A n w t N M S W j y y₀ y₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.bounded
  have := trees.formula
  have := design.bounded
  have := design.formula
  have ds : DefinableBoundedFunction₁ (fun i => s j i) := by definability
  have := ds.1
  have := ds.2
  let m := interleave ht w (s j)
  refine ⟨m, inferInstance, inferInstance, fun i _ => interleave_spec ht w i,
    fun _ hx => subcube_bijection ht hm (design.positions j hj) hx, ?_⟩
  obtain ⟨pf, lf, tf, _⟩ := trees.nodes _ (succ_le_iff_lt.mpr hj) _ hy
  obtain ⟨pg, lg, tg, _⟩ := trees.nodes _ hj.le _ h₀
  obtain ⟨ph, lh, th, _⟩ := trees.nodes _ hj.le _ h₁
  have d (c : V) : DefinableBoundedFunction₁ (fun z => T c z) := by definability
  have := (d ((j+1)*N+y)).1
  have := (d ((j+1)*N+y)).2
  have := (d (j*N+y₀)).1
  have := (d (j*N+y₀)).2
  have := (d (j*N+y₁)).1
  have := (d (j*N+y₁)).2
  exact exact_local_gap m ht hm le room big short scale
    (fun z hz lz => ⟨pf z hz lz, pg z hz lz, ph z hz lz⟩) tf tg th lf lg lh gap

lemma first_extra_cutoff (K : ℕ) (big : (firstThreshold K : V) ≤ log X) :
    (cutoff (2*firstScale K) 2 : V) ≤ log X := by
  have e : cutoff (2*firstScale K) 2 ≤ firstThreshold K := by
    have eq : cutoff (2*firstScale K) 2 = 2 + cutoff (2*firstScale K) 1 := by
      simp only [cutoff]
      omega
    rw [eq, firstThreshold]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  exact le_trans (Nat.cast_le.mpr e) big

end FFL.FirstOrder.Arithmetic.BoundedPrimes
