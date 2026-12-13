import BoundedPrimes.LagrangeRun

/-! A whole product on a curve has a polynomial code. The induction quantifies over one code, never over the sequence of coefficient vectors. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}


variable {path : V → V} [Bounded₁ path] [𝚺ᴬ₀.DefinableFunction₁ path]

theorem LagrangeRun.degree (run : LagrangeRun F w s k g U)
    (R : GridRoom p w K h s) (cap : d+2*(s-1) ≤ h)
    (hy : y < p) (ha : a < p) (hb : b < p)
    (curve : ∀ t < p, slot w p (path t) k = F.curve y t a b)
    (base : PolyRep F w K h d (fun t => g r (path t))) :
    PolyRep F w K h (d+2*(s-1)) (fun t => U ⟪r,path t⟫ (s-1)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  suffices ∀ i ≤ s-1, PolyRep F w K h (d+2*i) (fun t => U ⟪r,path t⟫ i) from this _ le_rfl
  intro i
  induction i using ISigma0.succ_induction
  · unfold PolyRep
    definability
  case zero =>
    intro _
    rw [mul_zero,add_zero]
    exact base.congr (fun t _ => (run.start r (path t)).symm)
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have hl := (omitted_lt R.positive lt (r%s)).1.trans R.below
    have lim := (add_le_add_right (Arithmetic.mul_le_mul_left hi) d).trans cap
    rw [mul_add,mul_one,← add_assoc] at lim ⊢
    apply ((ih lt.le).lagrange R.toPolySpace lim hy ha hb hl (r%s)).congr
    intro t ht
    rw [run.next _ _ _ lt, curve t ht]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
