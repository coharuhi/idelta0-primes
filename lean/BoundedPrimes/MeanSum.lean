import BoundedPrimes.MeanComparison

/-! Combine a short family of trees with one uniform formula and sum the individual error budgets. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {u : V → V → V → V} {v : V → V → V} {e : V → V}

lemma permute_family (du : DefinableBoundedFunction₃ u) :
    DefinableBoundedFunction₃ (fun j y t => u t j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

lemma family_column (du : DefinableBoundedFunction₃ u) (j y : V) :
    DefinableBoundedFunction₁ (fun t => u t j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

theorem Brief.mean_sum (l : Brief k) (du : DefinableBoundedFunction₃ u)
    (de : DefinableBoundedFunction₁ e) (h : ∀ t < k, MeanTree n N (e t) (v t) (u t)) :
    MeanTree n N (total k e) (fun y => total k (fun t => v t y))
      (fun j y => total k (fun t => u t j y)) := by
  have sum (j y : V) := l.tot (family_column du j y)
  refine ⟨l.family₂ (permute_family du),?_,?_,?_⟩
  · intro y hy
    exact ((sum 0 y).congr (g := fun t => v t y) (fun t ht => (h t ht).leaf y hy)).total_eq.symm
  · intro j hj y hy a ha b hb lo hi
    exact ((sum (j+1) y).scale 2).mono
      (((sum j a).add (sum j b)).add ((l.tot de).scale 2))
      (fun t ht => (h t ht).upper j hj y hy a ha b hb lo hi)
  · intro j hj y hy a ha b hb lo hi
    exact ((sum j a).add (sum j b)).mono
      (((sum (j+1) y).scale 2).add ((l.tot de).scale 2))
      (fun t ht => (h t ht).lower j hj y hy a ha b hb lo hi)

theorem Brief.weighted_tree (l : Brief k) (du : DefinableBoundedFunction₃ u)
    (df : DefinableBoundedFunction₁ f) (h : ∀ t < k, MeanTree n N E (v t) (u t)) :
    MeanTree n N (total k f * E) (fun y => total k (fun t => f t*v t y))
      (fun j y => total k (fun t => f t*u t j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have := df.1
  have := df.2
  rw [← l.right_times df E]
  exact l.mean_sum (v := fun t y => f t*v t y) (u := fun t j y => f t*u t j y)
    (by definability) (by definability) (fun t ht => (h t ht).scale (f t))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
