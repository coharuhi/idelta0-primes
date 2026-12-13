import BoundedPrimes.ListGram

/-! A short list of passing columns is small if the total agreement with each selected column has the required bound. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}


def Aligned (m n N : V) (U W A B : V → V → V) : Prop :=
  ∀ i < m, total n (U i) + total n (W i) = N ∧
    (total n (A i) = total n (B i) ∨
    (total n (A i) = total n (U i) ∧ total n (B i) = total n (W i)) ∨
    (total n (A i) = total n (W i) ∧ total n (B i) = total n (U i)))

theorem Brief.column_pass (l : Brief m) (r : Brief n)
    (da : DefinableBoundedFunction₂ A) (db : DefinableBoundedFunction₂ B)
    (active : CountOf n L N)
    (pass : ∀ j < n, D*total m (fun i => B i j)+m*truthBit (L j) ≤
      D*total m (fun i => A i j)) :
    D*total m (fun i => total n (B i))+m*N ≤ D*total m (fun i => total n (A i)) := by
  rw [l.swap r da,l.swap r db]
  exact (((r.tot (l.family (matrix_flip db))).scale D).add (Sums.scale active m)).mono
    ((r.tot (l.family (matrix_flip da))).scale D) pass

theorem Brief.list_inequality (l : Brief m) (r : Brief n)
    (du : DefinableBoundedFunction₂ U) (dw : DefinableBoundedFunction₂ W)
    (da : DefinableBoundedFunction₂ A) (db : DefinableBoundedFunction₂ B)
    (active : CountOf n L N) (align : Aligned m n N U W A B)
    (pass : ∀ j < n, D*total m (fun i => B i j)+m*truthBit (L j) ≤
      D*total m (fun i => A i j))
    (cap : ∀ j < n, 2*(total n (innerSum m U j) + total n (innerSum m W j)) ≤
      (N*(m+p*h)+m*h)*truthBit (L j)) :
    m*N^2 ≤ D^2*N*(N*(p*h)+m*h) := by
  apply list_energy (l.column_pass r da db active pass) _ (l.inner_bound r du dw active cap)
  have su := l.tot (square_function (r.family du))
  have sw := l.tot (square_function (r.family dw))
  apply (((l.tot (r.family da)).scale (2*D*N)).add (sum_constant m (D^2*N^2))).mono
    (((l.tot (r.family db)).scale (2*D*N)).add
      (((su.add sw).scale (2*D^2)).add (sum_constant m (N^2))))
  exact fun i hi => row_square D (align i hi).1 (align i hi).2

end FFL.FirstOrder.Arithmetic.BoundedPrimes
