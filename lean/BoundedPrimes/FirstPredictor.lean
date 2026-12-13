import BoundedPrimes.Predictor

/-! The first pass with no hypothesis about decoding. The two bounded prediction
relations are fixed before the choice of the source predicate P. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s R T : V → V → V} {P A : V → Prop}
variable {X n w t e S N M E D W : V} {a : ℕ}

/-- The leaves and averaging inequalities of (9), with denominator D
and tolerance 1/W. Unused low bits are propagated to both children. -/
structure Estimates (A : V → Prop) (n N D W : V) (r : V → V → V) : Prop where
  bounded : Bounded₂ r
  formula : 𝚺ᴬ₀.DefinableFunction₂ r
  range : ∀ j ≤ n, ∀ y < N, r j y ≤ D
  leaves : ∀ y < N, r 0 y = D * truthBit (A y)
  step : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    ¬ Apart (2*D) (2*(W*r (j+1) y)) (W*r j l + W*r j h)

def Roots (T : V → V → V) (N j y : V) := T (j*N+y) 1

theorem roots_defined [Bounded₂ T] [𝚺ᴬ₀.DefinableFunction₂ T] (N : V) :
    DefinableBoundedFunction₂ (Roots T N) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Roots
  definability

theorem HybridTrees.estimates [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (trees : HybridTrees s P A n w N M S T)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (d : Design n w t e s) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (le : M ≤ S) (short : S ≤ (log X)^a) (scale : W ≤ X)
    (rank : ∀ m < M, MaskRank w m (R m))
    (hard : ¬ Predictable (PredictL s R A n w N M e E) (PredictR s R A n w N M e E)
      P (predictorSize n N D) M W 2) :
    Estimates A n N S W (Roots T N) := by
  have := d.bounded
  have := d.formula
  have := trees.bounded
  have := trees.formula
  have defn := roots_defined (T := T) N
  refine ⟨defn.1, defn.2, ?_, ?_, ?_⟩
  · intro j hj y hy
    exact (trees.nodes j hj y hy).1 1 zero_lt_one
      (lt_of_lt_of_le one_lt_two (le_mul_self_of_pos_right ht.range_pos))
  · intro y hy
    simpa only [Roots, zero_mul, zero_add] using trees.start hn hy
  intro j hj y hy l hl h hh f₀ f₁ gap
  have bad := trees.failure d room big ht hm le short scale hj hy hl hh gap
  exact hard (bad.sample.predict room (le.trans short) d hj ht hm he hd rank hl hh f₀ f₁)

lemma first_table_power {L k Q : V} {p : ℕ} (room : CountRoom X a)
    (sizes : FirstSizes X L n w k Q e p) (hn : 1 ≤ n) :
    ∃ E D, Exponential e E ∧ Exponential (n*E) D ∧ D ≤ X := by
  obtain ⟨E, he, cube⟩ := sizes.table
  have one : 1 ≤ n*E := pos_iff_one_le.mp (mul_pos (pos_iff_one_le.mpr hn) he.range_pos)
  have size := Arithmetic.sq_le_sq.mp (cube_lengths one cube).2
  obtain ⟨b, lb, hex, _⟩ := log_pos room.pos
  obtain ⟨D, ⟨lt, hd⟩, _⟩ := power_initial_segment hex size
  exact ⟨E, D, he, hd, lt.trans lb⟩

lemma predictor_size (hn : Exponential n N) (ln : N ≤ X) (ld : D ≤ X) :
    predictorSize n N D ≤ X^4 := by
  have mul {b c a d : V} (l : b ≤ a) (r : c ≤ d) : b*c ≤ a*d :=
    (Arithmetic.mul_le_mul_right l).trans (Arithmetic.mul_le_mul_left r)
  calc
    _ ≤ X*(X*(X*X)) := mul ln (mul ln (mul (hn.lt.le.trans ln) ld))
    _ = _ := by rw [pow_succ, pow_succ, sq]; ac_rfl

/-- All descriptions are below X^4. The design, ranks, test pair and budget
are chosen independently of P and the precision. -/
theorem first_predictor_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X)
    (A : V → Prop) [𝚺ᴬ₀.DefinablePred A] :
    ∃ N M S C, Exponential n N ∧ Exponential w M ∧ 0 < S ∧
      S ≤ (log X)^(2*firstScale K) ∧ C ≤ X^4 ∧
      ∃ G H : V → V → Prop, 𝚺ᴬ₀.DefinableRel G ∧ 𝚺ᴬ₀.DefinableRel H ∧
        ∀ P : V → Prop, 𝚺ᴬ₀.DefinablePred P →
          ∃ r, ∀ W ≤ X, ¬ Predictable G H P C M W 2 → Estimates A n N S W r := by
  obtain ⟨B, z, S, N, h⟩ := initial_pass K big base wide hn size
  obtain ⟨M, le, hm⟩ := h.masks
  obtain ⟨E, D, he, hd, ld⟩ :=
    first_table_power h.room (first_design K big base wide hn size).2 hn
  obtain ⟨R, _, _, rank⟩ := mask_ranks h.room h.width M
  have := h.design.bounded
  have := h.design.formula
  let s := wordSets (firstBits K : V) (firstAlphabet K : V) w B z
  let e := ceilingLog (log X)/4
  refine ⟨N, M, S, predictorSize n N D, h.output, hm, h.seed.range_pos, h.short,
    predictor_size h.output h.output_le ld,
    PredictL s R A n w N M e E, PredictR s R A n w N M e E, inferInstance, inferInstance, ?_⟩
  intro P dp
  obtain ⟨T, trees⟩ := hybrid_trees (s := s) (P := P) (A := A) (n := n) (N := N)
    h.room h.seed h.short M
  exact ⟨Roots T N, fun _ scale => trees.estimates h.room (first_extra_cutoff K big)
    h.design h.seed h.output hm he hd le h.short scale rank⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
