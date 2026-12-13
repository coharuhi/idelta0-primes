import BoundedPrimes.GridFamily

/-! Sum all off-diagonal comparisons without multiplying the error by any quantity larger than the number of ordered pairs. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma Brief.cross_row (l : Brief k) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (hj : j < k)
    (off : ∀ i < k, i ≠ j → f i ≤ g i+E) :
    total k f + g j ≤ total k g + f j + k*E := by
  have one (u : V → V) : Sums k (fun i => u j*truthBit (i = j)) (u j) := by
    simpa only [mul_one] using Sums.scale (count_singleton hj) (u j)
  apply ((l.tot df).add (one g)).mono (((l.tot dg).add (one f)).add (sum_constant k E))
  intro i hi
  by_cases e : i = j
  · subst i
    simp only [truthBit,ite_true,mul_one]
    exact (add_comm _ _).le.trans le_self_add
  · simpa only [truthBit,e,ite_false,mul_zero,add_zero] using off i hi e

lemma Brief.cross_bound (l : Brief k) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g)
    (off : ∀ i < k, ∀ j < k, i ≠ j → f (i+k*j) ≤ g (i+k*j)+E) :
    total (k*k) f + total k (fun j => g (j+k*j)) ≤
      total (k*k) g + total k (fun j => f (j+k*j)) + k*(k*E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have rows {u : V → V} (du : DefinableBoundedFunction₁ u) :
      DefinableBoundedFunction₂ (fun j i => u (i+k*j)) ∧
        DefinableBoundedFunction₁ (fun j => u (j+k*j)) := by
    have := du.1
    have := du.2
    constructor <;> definability
  obtain ⟨f₁,f₂⟩ := rows df
  obtain ⟨g₁,g₂⟩ := rows dg
  rw [l.pack l df,l.pack l dg]
  apply ((l.tot (l.family f₁)).add (l.tot g₂)).mono
    (((l.tot (l.family g₁)).add (l.tot f₂)).add (sum_constant _ _))
  intro j hj
  exact l.cross_row (matrix_row f₁ j) (matrix_row g₁ j) hj (fun i hi => off i hi j hj)

theorem Brief.diagonal_error (l : Brief k) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g)
    (off : ∀ i < k, ∀ j < k, i ≠ j → ¬ Apart E (f (i+k*j)) (g (i+k*j))) :
    ¬ Apart (k*(k*E)) (total (k*k) f + total k (fun j => g (j+k*j)))
      (total (k*k) g + total k (fun j => f (j+k*j))) := by
  have h := l.cross_bound df dg (E := E)
    (fun i hi j hj ne => le_of_not_gt fun e => off i hi j hj ne (.inl e))
  have g' := l.cross_bound dg df (E := E)
    (fun i hi j hj ne => le_of_not_gt fun e => off i hi j hj ne (.inr e))
  exact fun e => e.elim h.not_gt g'.not_gt

end FFL.FirstOrder.Arithmetic.BoundedPrimes
