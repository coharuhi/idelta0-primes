import BoundedPrimes.BatchPredictor
import BoundedPrimes.EstimateTree

/-! Pack all row, stage and suffix parameters into one index for exact short
sums. The family of indices itself need not be short. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s T : V → V → V} {A : V → V → Prop} {P : V → Prop}
variable {X n w N M S D L W Q : V} {a : ℕ}

def JointTest (s : V → V → V) (P : V → Prop) (A : V → V → Prop) (n w N M c r : V) : Prop :=
  SeedFamily s P (A (c/((n+1)*N))) n w N M (c%((n+1)*N)) r

def RowTree (T : V → V → V) (n N i j z : V) := T (i*((n+1)*N)+j) z

theorem row_tree_defined [Bounded₂ T] [𝚺ᴬ₀.DefinableFunction₂ T] (n N i : V) :
    DefinableBoundedFunction₂ (RowTree T n N i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold RowTree
  definability

theorem batch_trees [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinableRel A]
    (room : CountRoom X a) (hs : Exponential (w*Q) S)
    (short : S ≤ (log X)^a) (n N M L : V) :
    ∃ T : V → V → V, Bounded₂ T ∧ 𝚺ᴬ₀.DefinableFunction₂ T ∧
      ∀ i < L, HybridTrees s P (A i) n w N M S (RowTree T n N i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := JointTest s P A n w N M
  have d : 𝚺ᴬ₀.DefinableRel F := by
    unfold F JointTest SeedFamily SeedTest Hybrid
    definability
  obtain ⟨T, b, dT, rows⟩ := seed_trees F (((n+1)*N)*L) hs room.pos
    (cutoff_step (c := 0) room.cutoff_le) short
  refine ⟨T, b, dT, ?_⟩
  intro i hi
  have df := row_tree_defined (T := T) n N i
  refine ⟨df.1, df.2, ?_⟩
  intro j hj y hy
  have lj : j*N+y < (n+1)*N := by
    simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
  have eq (r : V) : F (i*((n+1)*N)+(j*N+y)) r ↔ SeedTest s P (A i) n w N M j y r := by
    unfold F JointTest SeedFamily
    rw [div_mul_add _ _ lj, mod_mul_add_of_lt _ _ lj, div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy]
  obtain ⟨bound, leaf, tree, count⟩ := rows _ (join_lt lj hi)
  refine ⟨bound, ?_, tree, count.congr ?_⟩
  · intro r hr
    by_cases hit : F (i*((n+1)*N)+(j*N+y)) r
    · simp [RowTree, truthBit, (eq r).mp hit, (leaf r hr).1 hit]
    · simp [RowTree, truthBit, mt (eq r).mpr hit, (leaf r hr).2 hit]
  · intro r _
    exact congrArg truthBit (propext (eq r))

noncomputable def BatchOutput (hn : Exponential n N) (T : V → V → V) (W i z : V) :=
  asTree hn W (Roots (RowTree T n N i) N) z

theorem batch_output_defined [Bounded₂ T] [𝚺ᴬ₀.DefinableFunction₂ T]
    (hn : Exponential n N) (W : V) :
    DefinableBoundedFunction₂ (BatchOutput hn T W) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold BatchOutput asTree Roots RowTree
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
