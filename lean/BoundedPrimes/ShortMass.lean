import BoundedPrimes.TotalRules
import BoundedPrimes.CurvePermutation

/-! Exact indicator sums, permutation invariance and averaging a family of events over a short interval. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


noncomputable def tally (n : V) (P : V → Prop) := total n (fun i => (truthBit (P i) : V))

lemma bit_matrix (P : V → V → Prop) [𝚺ᴬ₀.DefinableRel P] :
    DefinableBoundedFunction₂ (fun i j => (truthBit (P i j) : V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : 𝚺ᴬ₀.DefinablePred (fun z => P (π₁ z) (π₂ z)) := by definability
  apply (definable_pair_lift (bit_defined (fun z => P (π₁ z) (π₂ z)))).of_iff
  intro v
  simp

lemma Brief.transport (l : Brief m) {G : V → V → Prop} (perm : PermutationGraph m G)
    {P Q : V → Prop} (dp : 𝚺ᴬ₀.DefinablePred P)
    (e : ∀ i < m, ∀ j < m, G i j → (P i ↔ Q j)) : tally m P = tally m Q :=
  l.reindex l perm.formula (bit_defined P) perm.forward perm.backward
    (fun i hi j hj h => congrArg _ (propext (e i hi j hj h)))

theorem Brief.symmetry (l : Brief m) (r : Brief n)
    (P : V → V → Prop) [𝚺ᴬ₀.DefinableRel P] (b : V)
    (eq : ∀ j < n, tally m (fun i => P i j) = b)
    (cap : ∀ i < m, tally n (P i) ≤ a) : n*b ≤ m*a := by
  have dp := bit_matrix P
  have e : total n (fun j => total m (fun i => truthBit (P i j))) = n*b :=
    ((sum_constant n b).congr (fun j hj => (eq j hj).symm)).total_eq
  rw [← e, ← l.swap r dp]
  exact (l.tot (r.family dp)).bound cap

lemma Brief.union_bound (l : Brief m) {P Q : V → Prop} (dp : 𝚺ᴬ₀.DefinablePred P)
    (dq : 𝚺ᴬ₀.DefinablePred Q) : tally m (fun i => P i ∨ Q i) ≤ tally m P + tally m Q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have du : 𝚺ᴬ₀.DefinablePred (fun i => P i ∨ Q i) := by definability
  apply Sums.mono (l.choose_count _) (Sums.add (l.choose_count P) (l.choose_count Q))
  intro i _
  by_cases a : P i <;> by_cases b : Q i <;> simp [truthBit,a,b]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
