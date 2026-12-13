import BoundedPrimes.PositionFormula

/-!
Start of §6.1. An arbitrary bounded predicate P supplies the output bit
on a restricted seed. The first j output bits occupy the low positions,
with every higher bit taken from the suffix word. A denotes the test.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n w N M j r y u : V} {s : V → V → V} {P A : V → Prop}

/-- Coordinate order is the supplied order, including for nonstandard w. -/
def Restricted (s : V → V → V) (w M r j u : V) : Prop :=
  u < M ∧ ∀ i < w, (digit i u = 1 ↔ digit (s j i) r = 1)

def OutputBit (s : V → V → V) (P : V → Prop) (w M r j : V) : Prop :=
  ∃ u < M, Restricted s w M r j u ∧ P u

def Hybrid (s : V → V → V) (P : V → Prop) (n w N M j y r v : V) : Prop :=
  v < N ∧ ∀ i < n, (digit i v = 1 ↔
    (i < j ∧ OutputBit s P w M r i) ∨ (¬i < j ∧ digit i y = 1))

def SeedTest (s : V → V → V) (P A : V → Prop) (n w N M j y r : V) : Prop :=
  ∃ v < N, Hybrid s P n w N M j y r v ∧ A v

theorem hybrid_zero (hy : y < N) (s : V → V → V) (P : V → Prop) (n w M r : V) :
    Hybrid s P n w N M 0 y r y := by
  refine ⟨hy, ?_⟩
  intro i _
  simp

theorem hybrid_full {v : V} (h : Hybrid s P n w N M n y r v) :
    ∀ i < n, (digit i v = 1 ↔ OutputBit s P w M r i) := by
  intro i hi
  simpa [hi] using h.2 i hi

variable [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]

theorem restricted_unique (s : V → V → V) [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    (hm : Exponential w M) (r j : V) : ∃! u, Restricted s w M r j u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴬ₀.DefinablePred (fun i => digit (s j i) r = 1) := by definability
  exact bit_comprehension (P := fun i => digit (s j i) r = 1) hm

theorem output_bit (hm : Exponential w M) (h : Restricted s w M r j u) :
    OutputBit s P w M r j ↔ P u := by
  constructor
  · rintro ⟨v, _, h', hit⟩
    rwa [(restricted_unique s hm r j).unique h' h] at hit
  · exact fun hit => ⟨u, h.1, h, hit⟩

variable [𝚺ᴬ₀.DefinablePred P]

instance output_defined (w M : V) : 𝚺ᴬ₀.DefinableRel (OutputBit s P w M) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OutputBit Restricted
  definability

theorem hybrid_unique (hn : Exponential n N) (w M j y r : V) :
    ∃! v, Hybrid s P n w N M j y r v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => (i < j ∧ OutputBit s P w M r i) ∨ (¬i < j ∧ digit i y = 1)
  have d : 𝚺ᴬ₀.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hn

theorem seed_test_zero (hn : Exponential n N) (hy : y < N) (w M r : V) :
    SeedTest s P A n w N M 0 y r ↔ A y := by
  have h := hybrid_zero hy s P n w M r
  constructor
  · rintro ⟨v, _, hv, hit⟩
    rwa [(hybrid_unique hn w M 0 y r).unique hv h] at hit
  · exact fun hit => ⟨_, hy, h, hit⟩

/-- Pack the index (j,y) as j*N+y. There is no restriction on the
number of indices for the uniform family of seed trees. -/
def SeedFamily (s : V → V → V) (P A : V → Prop) (n w N M c r : V) : Prop :=
  SeedTest s P A n w N M (c/N) (c%N) r

instance seed_family_defined [𝚺ᴬ₀.DefinablePred A] (n w N M : V) :
    𝚺ᴬ₀.DefinableRel (SeedFamily s P A n w N M) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SeedFamily SeedTest Hybrid
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
