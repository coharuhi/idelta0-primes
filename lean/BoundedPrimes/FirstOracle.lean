import BoundedPrimes.BatchTrees
import BoundedPrimes.Reconstruction

/-! One missed edit suffices for every row of the first pass. The hypothesis
is the per-location coding input from §5, including its numerical bounds. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X n N w M L W k C : V} {G H : V → V → Prop}

/-- Metatheoretic schema for §5, for pairs of uniformly bounded tests.
Only one instance is used in each pass for each input family. -/
def CodingFor (X limit M W k : V) : Prop :=
  ∀ C ≤ limit, ∀ G H : V → V → Prop, 𝚺ᴬ₀.DefinableRel G → 𝚺ᴬ₀.DefinableRel H →
    ∃ a : ℕ, CountRoom X a ∧ Coding G H X C M W k a

theorem CodingFor.source {limit : V} (code : CodingFor X limit M W k) (le : C ≤ limit)
    [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] :
    ∃ P : V → Prop, 𝚺ᴬ₀.DefinablePred P ∧ ¬Predictable G H P C M W k := by
  obtain ⟨_, room, loc⟩ := code C le G H inferInstance inferInstance
  exact loc.hard room

theorem first_seed_oracle (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X)
    (power : Exponential n N) (hm : Exponential w M) (scale : W ≤ X)
    (code : CodingFor X (X^4*L) M W 2) :
    ∃ S, 0 < S ∧ S ≤ (log X)^(2*firstScale K) ∧ SeedOracle N (W*S) S L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨B, z, S, N', h⟩ := initial_pass K big base wide hn size
  have eq := h.output.uniq power
  subst N'
  obtain ⟨M', le, hm'⟩ := h.masks
  rw [hm'.uniq hm] at le
  obtain ⟨E, D, he, hd, ld⟩ :=
    first_table_power h.room (first_design K big base wide hn size).2 hn
  obtain ⟨R, _, _, rank⟩ := mask_ranks h.room h.width M
  have := h.design.bounded
  have := h.design.formula
  let s := wordSets (firstBits K : V) (firstAlphabet K : V) w B z
  let e := ceilingLog (log X)/4
  let C := predictorSize n N D
  have bound : C*L ≤ X^4*L := Arithmetic.mul_le_mul_right (predictor_size power h.output_le ld)
  refine ⟨S, h.seed.range_pos, h.short, ?_⟩
  intro A dA
  obtain ⟨P, dp, hard⟩ := code.source (G := BatchL s R A n w N M e E C)
    (H := BatchR s R A n w N M e E C) bound
  obtain ⟨T, _, _, rows⟩ := batch_trees (s := s) (P := P) (A := A) h.room h.seed h.short n N M L
  have df := batch_output_defined (T := T) power W
  refine ⟨_, df.1, df.2, ?_⟩
  intro i hi
  have : 𝚺ᴬ₀.DefinablePred (A i) := by definability
  have est := (rows i hi).estimates h.room (first_extra_cutoff K big)
    h.design h.seed power hm he hd le h.short scale rank (row_hard hi hard)
  exact est.tree power

end FFL.FirstOrder.Arithmetic.BoundedPrimes
