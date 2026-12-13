import BoundedPrimes.PackSum

/-! Moments of independent coordinates of one packed word. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


theorem Brief.coord (l : Brief m) (df : DefinableBoundedFunction₁ f) :
    total (m*m) (fun z => f (z%m)) = m*total m f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  rw [l.unpack l (f := fun z => f (z%m)) (q := fun _ i => f i)
    (by definability) (by definability) (fun i hi j _ => congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

theorem Brief.product (l : Brief m) (r : Brief n)
    (df : DefinableBoundedFunction₁ f) (dg : DefinableBoundedFunction₁ g) :
    total (m*n) (fun z => f (z%m)*g (z/m)) = total m f * total n g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have h (i : V) (hi : i < m) (j : V) (_ : j < n) :
      f ((i+m*j)%m)*g ((i+m*j)/m) = f i*g j := by rw [low_pack hi,high_pack hi]
  rw [l.unpack r (f := fun z => f (z%m)*g (z/m)) (q := fun j i => f i*g j)
    (by definability) (by definability) h]
  exact (congrArg (total n) (funext fun j => l.right_times df (g j))).trans (r.times dg _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
