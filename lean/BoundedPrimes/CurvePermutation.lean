import BoundedPrimes.VectorCurve
import BoundedPrimes.Counting

/-! Two changes of variables on the space of pairs of packed vectors. A
bounded graph with one entry in every row and column preserves short counts. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P y t t' X D r : V} {d : ℕ}

structure PermutationGraph (D : V) (G : V → V → Prop) : Prop where
  formula : 𝚺ᴬ₀.DefinableRel G
  forward : ∀ i < D, ∃! j, j < D ∧ G i j
  backward : ∀ j < D, ∃! i, i < D ∧ G i j

theorem PermutationGraph.transfer {G : V → V → Prop} {U T : V → Prop}
    (h : PermutationGraph D G) (room : CountRoom X d) (short : D ≤ (log X)^d)
    (du : 𝚺ᴬ₀.DefinablePred U) (s : CountOf D U r)
    (matchval : ∀ i < D, ∀ j < D, G i j → (U i ↔ T j)) : CountOf D T r := by
  have := h.formula
  have := (bit_defined U).1
  have := (bit_defined U).2
  exact sum_reindex (P := G) (c := 0) s room.pos room.cutoff_le short short
    (fun i _ => room.bit (U i)) h.forward h.backward (fun i hi j hj e => by
      rw [matchval i hi j hj e])

lemma pair_outputs {R T : V → Prop} (r : ∃! a, a < P ∧ R a) (s : ∃! b, b < P ∧ T b) :
    ∃! z, z < P*P ∧ R (z%P) ∧ T (z/P) := by
  obtain ⟨a, ⟨ha, ea⟩, ua⟩ := r
  obtain ⟨b, ⟨hb, eb⟩, ub⟩ := s
  apply pair_unique (R := fun u v => R u ∧ T v)
  exact ⟨a, ha, b, hb, ⟨ea,eb⟩, fun u hu v hv h => ⟨ua u ⟨hu,h.1⟩, ub v ⟨hv,h.2⟩⟩⟩

namespace WordField

variable (F : WordField p)

def CurvePair (w m P y t t' q z : V) : Prop :=
  F.OnCurve w m y t (q%P) (q/P) (z%P) ∧ F.OnCurve w m y t' (q%P) (q/P) (z/P)

def Anchor (w m P y t q z : V) : Prop :=
  F.OnCurve w m y t (q%P) (q/P) (z%P) ∧ q/P = z/P

theorem curve_permutation (hp : Exponential w p) (hP : Exponential (w*m) P)
    (ht : t < p) (ht' : t' < p) (nt : t ≠ 0) (nt' : t' ≠ 0) (ne : t ≠ t') (y : V) :
    PermutationGraph (P*P) (F.CurvePair w m P y t t') := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  refine ⟨?_, fun q _ => pair_outputs (F.curve_value hp hP ht y (q%P) (q/P))
    (F.curve_value hp hP ht' y (q%P) (q/P)),
    fun z _ => F.vector_two_points hp hP ht ht' nt nt' ne y (z%P) (z/P)⟩
  unfold CurvePair
  definability

theorem anchor_permutation (hp : Exponential w p) (hP : Exponential (w*m) P)
    (ht : t < p) (nt : t ≠ 0) (y : V) :
    PermutationGraph (P*P) (F.Anchor w m P y t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · unfold Anchor
    definability
  · intro q hq
    exact pair_outputs (T := fun b => q/P = b) (F.curve_value hp hP ht y (q%P) (q/P))
      ⟨q/P, ⟨div_lt_of_lt_mul hq, rfl⟩, fun _ e => e.2.symm⟩
  · intro z hz
    obtain ⟨a, ⟨ha, ea⟩, ua⟩ := F.vector_one_point hp hP ht nt y (z/P) (z%P)
    apply pair_unique (R := fun u v => F.OnCurve w m y t u v (z%P) ∧ v = z/P)
    refine ⟨a, ha, z/P, div_lt_of_lt_mul hz, ⟨ea,rfl⟩, ?_⟩
    rintro u hu v _ ⟨e, rfl⟩
    exact ⟨ua u ⟨hu,e⟩,rfl⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
