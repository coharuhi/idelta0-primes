import BoundedPrimes.LagrangeFactor

/-! The row index r encodes the previous row j and one extra digit r % s. The second input is the full vector of evaluation points. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}


structure LagrangeRun (F : WordField p) (w s k : V) (g U : V → V → V) : Prop where
  bound : Bounded₂ U
  formula : 𝚺ᴬ₀.DefinableFunction₂ U
  small : ∀ t i, U t i < p
  start : ∀ r x, U ⟪r,x⟫ 0 = g r x
  next : ∀ r x, ∀ i < s-1, U ⟪r,x⟫ (i+1) =
    lagStep F (r%s) (omitDigit s (r%s) i) (slot w p x k) (U ⟪r,x⟫ i)

theorem lagrange_run (R : GridRoom p w K h s) (F : WordField p)
    (k : V) [Bounded₂ g] [𝚺ᴬ₀.DefinableFunction₂ g] (hg : ∀ r x, g r x < p) :
    ∃ U, LagrangeRun F w s k g U := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let init := fun t => g (π₁ t) (π₂ t)
  let step := fun t i u => lagStep F ((π₁ t)%s)
    (omitDigit s ((π₁ t)%s) i) (slot w p (π₂ t) k) u
  have di : DefinableBoundedFunction₁ init := by unfold init; definability
  have ds : DefinableBoundedFunction₃ step := by unfold step lagStep; definability
  have := di.1
  have := di.2
  have := ds.1
  have := ds.2
  obtain ⟨B,hB⟩ := R.block (sub_le_self s 1)
  have closed (t : V) (i : V) (hi : i < s-1) (u : V) (hu : u < p) : step t i u < p :=
    lag_lt F _ ((omitted_lt R.positive hi _).1.trans R.below) (slot_lt R.hp _ _) hu
  obtain ⟨U,run⟩ := uniform_block R.hp hB init step (fun t => hg _ _) closed
  exact ⟨U,run.bound,run.formula,run.small,fun r x => by simpa [init] using run.start ⟪r,x⟫,
    fun r x i hi => by simpa [step] using run.next ⟪r,x⟫ i hi⟩

namespace LagrangeRun

variable (run : LagrangeRun F w s k g U) (R : GridRoom p w K h s)
include run R

theorem at_digit (hit : slot w p x k = r%s) :
    U ⟪r,x⟫ (s-1) = g r x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  suffices ∀ i ≤ s-1, U ⟪r,x⟫ i = U ⟪r,x⟫ 0 by rw [this _ le_rfl,run.start]
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => rfl
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    obtain ⟨ls,ne⟩ := omitted_lt R.positive lt (r%s)
    rw [run.next _ _ _ lt, hit, lag_keep F ((mod_lt r R.positive).trans R.below)
      (ls.trans R.below) ne (run.small _ _), ih lt.le]

theorem off_digit (hx : slot w p x k < s) (miss : slot w p x k ≠ r%s) :
    U ⟪r,x⟫ (s-1) = 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  obtain ⟨j, hj, eq⟩ := omitted_hits (mod_lt r R.positive) hx miss
  suffices ∀ i ≤ s-1, j < i → U ⟪r,x⟫ i = 0 from this _ le_rfl hj
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero => exact fun _ lt => (lt.not_ge (Arithmetic.zero_le j)).elim
  case succ i ih =>
    intro hi ji
    have lt := succ_le_iff_lt.mp hi
    rw [run.next _ _ _ lt]
    rcases (lt_succ_iff_le.mp ji).eq_or_lt with e | e
    · subst i
      rw [eq,lag_hit F _ (hx.trans R.below) (run.small _ _)]
    · rw [ih lt.le e]
      exact lag_zero F _ ((omitted_lt R.positive lt _).1.trans R.below) (slot_lt R.hp _ _)

end LagrangeRun

end FFL.FirstOrder.Arithmetic.BoundedPrimes
