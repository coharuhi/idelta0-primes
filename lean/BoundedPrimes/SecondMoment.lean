import BoundedPrimes.Gram

/-! First and second moments for short matrices with constant column means and uncorrelated distinct columns. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


theorem Brief.column_mean (l : Brief m) (r : Brief n) {U : V → V → V}
    (du : DefinableBoundedFunction₂ U) (eq : ∀ j < n, total m (fun i => U i j) = m*a) :
    total m (fun i => total n (U i)) = m*(n*a) := by
  rw [l.swap r du, ((sum_constant n (m*a)).congr (fun j hj => (eq j hj).symm)).total_eq]
  ac_rfl

theorem Brief.diagonal (r : Brief n) {U : V → V → V} (du : DefinableBoundedFunction₂ U)
    (diag : ∀ j < n, U j j ≤ b)
    (off : ∀ j < n, ∀ k < n, j ≠ k → U j k ≤ a) :
    total n (fun j => total n (U j)) ≤ n*(n*a+b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  apply (r.tot (r.family du)).bound
  intro j hj
  have row : DefinableBoundedFunction₁ (fun k => U j k) := by definability
  have e : Sums n (fun k => b*truthBit (k = j)) b := by
    have q := sum_single (f := fun k => b*truthBit (k = j)) hj
      (fun i _ ne => by simp [truthBit,ne])
    simpa only [truthBit,ite_true,mul_one] using q
  apply (r.tot row).mono ((sum_constant n a).add e)
  intro k hk
  by_cases ne : j = k
  · subst k
    simp only [truthBit,ite_true,mul_one]
    exact (diag j hj).trans le_add_self
  · exact (off j hj k hk ne).trans le_self_add

theorem Brief.second_moment (l : Brief m) (r : Brief n) {U : V → V → V}
    (du : DefinableBoundedFunction₂ U) (cap : ∀ i < m, ∀ j < n, U i j ≤ b)
    (off : ∀ j < n, ∀ k < n, j ≠ k → total m (fun i => U i j * U i k) = m*(a*a)) :
    total m (fun i => total n (U i)*total n (U i)) ≤
      m*((n*a)*(n*a)) + n*(m*(b*b)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  rw [l.gram r du du]
  have diag (j : V) (hj : j < n) :
      total m (fun i => U i j*U i j) ≤ m*(b*b) := by
    have d : DefinableBoundedFunction₁ (fun i => U i j*U i j) := by definability
    exact (l.tot d).bound (fun i hi => times_le (cap i hi j hj) (cap i hi j hj))
  exact (r.diagonal (l.gram_def du du) diag
    (fun j hj k hk ne => (off j hj k hk ne).le)).trans_eq (by grind)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
