import BoundedPrimes.SeedOracle

/-! Full-length pass given the second design, available powers and a uniform
seed estimator. The estimate may be chosen after the source and the oracle. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {X n N w M t S e E B D W η : V}
variable {s T R : V → V → V} {P A : V → Prop}

theorem ApproxRows.estimates [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (rows : ApproxRows s P A n w N M S D η T)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (d : Design n w t e s) (ht : Exponential t S) (hm : Exponential w M)
    (he : Exponential e E) (hb : Exponential (n*E) B)
    (short : M ≤ (log X)^a) (space : 2*((2*W)*D) < X^(c+1))
    (pd : 0 < D) (budget : t*(2*((2*W)*η)) ≤ D)
    (rank : ∀ m < M, MaskRank w m (R m))
    (hard : ¬ Predictable (PredictL s R A n w N M e E) (PredictR s R A n w N M e E)
      P (predictorSize n N B) M W 1) :
    Estimates A n N D W (Roots T N) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := rows.bounded
  have := rows.formula
  have defn := roots_defined (T := T) N
  refine ⟨defn.1, defn.2, ?_, ?_, ?_⟩
  · intro j hj y hy
    exact (rows.nodes j hj y hy).bound 1 zero_lt_one
      (lt_of_lt_of_le one_lt_two (le_mul_self_of_pos_right ht.range_pos))
  · intro y hy
    simpa only [Roots, zero_mul, zero_add] using rows.start y hy
  intro j hj y hy l hl h hh f₀ f₁ gap
  have df (i : V) : DefinableBoundedFunction₁ (fun z => T i z) := by definability
  have := (df ((j+1)*N+y)).1
  have := (df ((j+1)*N+y)).2
  have := (df (j*N+l)).1
  have := (df (j*N+l)).2
  have := (df (j*N+h)).1
  have := (df (j*N+h)).2
  have bad := approximate_sample d hj ht hm pd room big short space budget
    (rows.nodes _ (succ_le_iff_lt.mpr hj) _ hy) (rows.nodes _ hj.le _ hl)
    (rows.nodes _ hj.le _ hh) gap
  exact hard (bad.predict room short d hj ht hm he hb rank hl hh f₀ f₁)

/-- The predictor pair does not depend on the seed estimator. -/
theorem second_predictor_pass (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (d : Design n w t e s) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hb : Exponential (n*E) B)
    (short : M ≤ (log X)^a) (A : V → Prop) [𝚺ᴬ₀.DefinablePred A] :
    ∃ G H : V → V → Prop, 𝚺ᴬ₀.DefinableRel G ∧ 𝚺ᴬ₀.DefinableRel H ∧
      ∀ P : V → Prop, 𝚺ᴬ₀.DefinablePred P → ∀ D η, 0 < D → SeedOracle S D η ((n+1)*N) →
        ∃ r, ∀ W, 2*((2*W)*D) < X^(c+1) → t*(2*((2*W)*η)) ≤ D →
          ¬ Predictable G H P (predictorSize n N B) M W 1 → Estimates A n N D W r := by
  obtain ⟨R, _, _, rank⟩ := mask_ranks room (hm.lt.le.trans short) M
  have := d.bounded
  have := d.formula
  refine ⟨PredictL s R A n w N M e E, PredictR s R A n w N M e E,
    inferInstance, inferInstance, ?_⟩
  intro P dp D η pd oracle
  obtain ⟨T, rows⟩ := oracle.hybrids (s := s) (P := P) (A := A) hn w M
  exact ⟨Roots T N, fun _ space budget => rows.estimates room big d ht hm he hb
    short space pd budget rank⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
