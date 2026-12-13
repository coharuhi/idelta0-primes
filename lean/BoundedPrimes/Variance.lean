import BoundedPrimes.SecondMoment
import BoundedPrimes.TailSquare

/-! An exact tail bound on the number of deficient rows when every pair of distinct columns is uncorrelated. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


theorem Brief.variance (l : Brief m) (r : Brief n) (hn : 0 < n) (hc : 0 < c)
    {U : V → V → V} (du : DefinableBoundedFunction₂ U) {D : V} {P : V → Prop}
    (dp : 𝚺ᴬ₀.DefinablePred P)
    (cap : ∀ i < m, ∀ j < n, U i j ≤ 2*c)
    (mean : ∀ j < n, total m (fun i => U i j) = m*a)
    (off : ∀ j < n, ∀ k < n, j ≠ k → total m (fun i => U i j * U i k) = m*(a*a))
    (low : ∀ i < m, P i → D*total n (U i)+n*c ≤ D*(n*a)) :
    n*tally m P ≤ m*(8*D^2) := by
  have sqd {z : V → V} (dz : DefinableBoundedFunction₁ z) :
      DefinableBoundedFunction₁ (fun i => z i*z i) := by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have := dz.1
    have := dz.2
    definability
  have sd := r.family du
  have e := l.column_mean r du mean
  have s := l.tot sd
  rw [e] at s
  have b := brief_chebyshev (l.choose_count P) s (l.tot (sqd sd))
    (l.second_moment r du cap off) low
  apply (mul_le_mul_iff_right₀ (mul_pos hn (mul_pos hc hc))).mp
  change n*(c*c)*(n*total m (fun i => truthBit (P i))) ≤ _
  rw [show n*(c*c)*(n*total m (fun i => truthBit (P i))) =
      n*c*(n*c)*total m (fun i => truthBit (P i)) by ac_rfl]
  apply b.trans
  have le : (4 : V) ≤ 8 := by simpa using (Nat.cast_le (α := V)).mpr (by decide : 4 ≤ 8)
  apply le_trans _ (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left
    (Arithmetic.mul_le_mul_right le)))
  exact le_of_eq (by grind)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
