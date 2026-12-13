import BoundedPrimes.LagrangeDegree

/-! Sum one coordinate's Lagrange terms. The partial sum has the same degree bound as the terms. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}


structure LagrangeSum (F : WordField p) (s : V) (U S : V → V → V) : Prop where
  bound : Bounded₂ S
  formula : 𝚺ᴬ₀.DefinableFunction₂ S
  small : ∀ t i, S t i < p
  start : ∀ j x, S ⟪j,x⟫ 0 = 0
  next : ∀ j x, ∀ i < s, S ⟪j,x⟫ (i+1) =
    fieldAdd p (S ⟪j,x⟫ i) (U ⟪j*s+i,x⟫ (s-1))

theorem lagrange_sum (R : GridRoom p w K h s) (run : LagrangeRun F w s k g U) :
    ∃ S, LagrangeSum F s U S := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  let init := fun _ : V => (0 : V)
  let step := fun t i u => fieldAdd p u (U ⟪π₁ t*s+i,π₂ t⟫ (s-1))
  have di : DefinableBoundedFunction₁ init := by unfold init; definability
  have ds : DefinableBoundedFunction₃ step := by unfold step; definability
  have := di.1
  have := di.2
  have := ds.1
  have := ds.2
  obtain ⟨B,hB⟩ := R.block le_rfl
  have closed (t : V) (i : V) (_ : i < s) (u : V) (hu : u < p) : step t i u < p :=
    F.closed.add_lt _ hu _ (run.small _ _)
  obtain ⟨S,sum⟩ := uniform_block R.hp hB init step (fun _ => F.pow.pos) closed
  exact ⟨S,sum.bound,sum.formula,sum.small,fun j x => sum.start ⟪j,x⟫,
    fun j x i hi => by simpa [step] using sum.next ⟪j,x⟫ i hi⟩

namespace LagrangeSum

variable (sum : LagrangeSum F s U S) (R : GridRoom p w K h s)
include sum R

theorem degree {path : V → V} [Bounded₁ path] [𝚺ᴬ₀.DefinableFunction₁ path]
    (terms : ∀ i < s, PolyRep F w K h d (fun t => U ⟪j*s+i,path t⟫ (s-1))) :
    PolyRep F w K h d (fun t => S ⟪j,path t⟫ s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := sum.bound
  have := sum.formula
  suffices ∀ i ≤ s, PolyRep F w K h d (fun t => S ⟪j,path t⟫ i) from this _ le_rfl
  intro i
  induction i using ISigma0.succ_induction
  · unfold PolyRep
    definability
  case zero =>
    intro _
    exact (PolyRep.constant R.toPolySpace F d F.pow.pos).congr
      (fun t _ => (sum.start _ _).symm)
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    exact ((ih lt.le).add (terms i lt) R.toPolySpace).congr (fun t _ => (sum.next _ _ _ lt).symm)

theorem at_grid (run : LagrangeRun F w s k g U) (hx : slot w p x k < s) (j : V) :
    S ⟪j,x⟫ s = g (j*s+slot w p x k) x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := sum.bound
  have := sum.formula
  let l := slot w p x k
  let v := g (j*s+l) x
  have inv (i : V) : i ≤ s →
      (i ≤ l → S ⟪j,x⟫ i = 0) ∧ (l < i → S ⟪j,x⟫ i = v) := by
    induction i using ISigma0.succ_induction
    · definability
    case zero => exact fun _ => ⟨fun _ => sum.start _ _,fun h => (h.not_ge (Arithmetic.zero_le _)).elim⟩
    case succ i ih =>
      intro hi
      have lt := succ_le_iff_lt.mp hi
      have eq : (j*s+i)%s = i := mod_mul_add_of_lt _ _ lt
      rw [sum.next _ _ _ lt]
      by_cases e : l = i
      · subst i
        rw [run.at_digit R (show slot w p x k = (j*s+l)%s from eq.symm), (ih lt.le).1 le_rfl,
          F.zero_add (show g (j*s+l) x < p by rw [← run.start]; exact run.small _ _)]
        exact ⟨fun h => ((lt_add_one _).not_ge h).elim,fun _ => rfl⟩
      · rw [run.off_digit R hx (by rwa [eq]),F.add_zero (sum.small _ _)]
        exact ⟨fun h => (ih lt.le).1 (le_trans le_self_add h),
          fun h => (ih lt.le).2 (lt_of_le_of_ne (lt_succ_iff_le.mp h) e)⟩
  exact (inv s le_rfl).2 hx

end LagrangeSum

end FFL.FirstOrder.Arithmetic.BoundedPrimes
