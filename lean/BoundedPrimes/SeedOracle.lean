import BoundedPrimes.ApproxSample

/-! A single bounded formula for all rows, with a possible nonzero error.
Repair stage zero with a constant row, independently of other stages. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s T : V → V → V} {P A : V → Prop} {n N w M S D η : V}

/-- One instance is needed for the entire parameterized test family. -/
def SeedOracle (S D η L : V) : Prop :=
  ∀ F : V → V → Prop, 𝚺ᴬ₀.DefinableRel F →
    ∃ T : V → V → V, Bounded₂ T ∧ 𝚺ᴬ₀.DefinableFunction₂ T ∧
      ∀ i < L, SeedRow S D η (F i) (T i)

structure ApproxRows (s : V → V → V) (P A : V → Prop) (n w N M S D η : V)
    (T : V → V → V) : Prop where
  bounded : Bounded₂ T
  formula : 𝚺ᴬ₀.DefinableFunction₂ T
  nodes : ∀ j ≤ n, ∀ y < N, SeedRow S D η (SeedTest s P A n w N M j y) (T (j*N+y))
  start : ∀ y < N, T y 1 = D * truthBit (A y)

noncomputable def repaired (T : V → V → V) (A : V → Prop) (N D i z : V) : V :=
  if i < N then D * truthBit (A i) else T i z

theorem repaired_defined [Bounded₂ T] [𝚺ᴬ₀.DefinableFunction₂ T]
    [𝚺ᴬ₀.DefinablePred A] (N D : V) : DefinableBoundedFunction₂ (repaired T A N D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (fun i z => D + T i z) := by definability
  obtain ⟨b, hb⟩ := d.1
  have df : 𝚺ᴬ₀.DefinableRel₃ (fun v i z => (i < N ∧
      ((A i ∧ v = D) ∨ (¬A i ∧ v = 0))) ∨ (¬i < N ∧ v = T i z)) := by
    definability
  refine ⟨⟨b, fun v => le_trans ?_ (hb v)⟩, df.of_iff ?_⟩
  · unfold repaired
    split
    · by_cases hit : A (v 0)
      · simpa only [truthBit, hit, ↓reduceIte, mul_one] using
          (show D ≤ D + T (v 0) (v 1) from le_self_add)
      · simp [truthBit, hit]
    · exact le_add_self
  · intro v
    by_cases h : v 1 < N <;> by_cases hit : A (v 1) <;> simp [repaired, truthBit, h, hit]

theorem SeedOracle.hybrids [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (oracle : SeedOracle S D η ((n+1)*N)) (hn : Exponential n N) (w M : V) :
    ∃ T, ApproxRows s P A n w N M S D η T := by
  obtain ⟨T, _, _, rows⟩ := oracle (SeedFamily s P A n w N M) inferInstance
  have defn := repaired_defined (T := T) (A := A) N D
  refine ⟨_, defn.1, defn.2, ?_, fun y hy => by simp [repaired, hy]⟩
  intro j hj y hy
  by_cases z : j = 0
  · subst j
    have eq : repaired T A N D (0*N+y) = fun _ => D * truthBit (A y) := by
      funext i
      simp [repaired, hy]
    rw [eq]
    constructor
    · intro _ _ _
      by_cases hit : A y <;> simp [truthBit, hit]
    · intro i _
      rw [seed_test_zero hn hy]
    · constructor <;> intro i _ _ <;> simp [two_mul]
  · have l : ¬ j*N+y < N := not_lt.mpr
      (le_trans (le_mul_self_of_pos_left (pos_iff_ne_zero.mpr z)) le_self_add)
    have eq : repaired T A N D (j*N+y) = T (j*N+y) := by
      funext i
      simp [repaired, l]
    rw [eq]
    have lt : j*N+y < (n+1)*N := by
      simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
    have row := rows _ lt
    unfold SeedFamily at row
    rwa [div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy] at row

end FFL.FirstOrder.Arithmetic.BoundedPrimes
