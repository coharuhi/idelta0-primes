import BoundedPrimes.Word

/-! Uniform execution of one block for every value of an unbounded parameter. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h n a b c x y z u v t i d : V}


theorem choose_table {D : V → V → V → Prop} [𝚺ᴬ₀.DefinableRel₃ D]
    (ex : ∀ t i, ∃! y, y < p ∧ D t i y) :
    ∃ U : V → V → V, Bounded₂ U ∧ 𝚺ᴬ₀.DefinableFunction₂ U ∧
      ∀ t i, U t i < p ∧ D t i (U t i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let U := fun t i => Classical.choose! (ex t i)
  have spec (t i : V) : U t i < p ∧ D t i (U t i) := Classical.choose!_spec (ex t i)
  have g : 𝚺ᴬ₀.DefinableRel₃ (fun y t i => y < p ∧ D t i y) := by definability
  exact ⟨U, ⟨&p, fun v => by simpa using (spec (v 0) (v 1)).1.le⟩,
    g.of_iff (fun _ => Classical.choose!_eq_iff_right _),spec⟩

structure BlockValues (p n : V) (init : V → V) (step : V → V → V → V)
    (U : V → V → V) : Prop where
  bound : Bounded₂ U
  formula : 𝚺ᴬ₀.DefinableFunction₂ U
  small : ∀ t i, U t i < p
  start : ∀ t, U t 0 = init t
  next : ∀ t, ∀ i < n, U t (i+1) = step t i (U t i)

theorem uniform_block (hp : Exponential w p) (hK : Exponential (w*n) K)
    (init : V → V) (step : V → V → V → V)
    [Bounded₁ init] [𝚺ᴬ₀.DefinableFunction₁ init]
    [Bounded₃ step] [𝚺ᴬ₀.DefinableFunction₃ step]
    (start : ∀ t, init t < p) (closed : ∀ t, ∀ i < n, ∀ x < p, step t i x < p) :
    ∃ U, BlockValues p n init step U := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun t i x y => (i < n ∧ y = step t i x) ∨ (¬i < n ∧ y = 0)
  have dr (t : V) : 𝚺ᴬ₀.DefinableRel₃ (R t) := by unfold R; definability
  have tr (t : V) : Transition (R t) p := by
    intro i x hx
    by_cases h : i < n
    · exact ⟨_,⟨closed t i h x hx,Or.inl ⟨h,rfl⟩⟩,fun _ e => (e.2.resolve_right (fun k => k.1 h)).2⟩
    · exact ⟨0,⟨hp.range_pos,Or.inr ⟨h,rfl⟩⟩,fun _ e => (e.2.resolve_left (fun k => h k.1)).2⟩
  let I := fun t i y => Block (R t) w p K 0 i (init t) y
  have di : 𝚺ᴬ₀.DefinableRel₃ I := by unfold I Block BlockRun R; definability
  have it (t : V) := one_block (tr t) hp hK
  let D := fun t i y => (i ≤ n ∧ I t i y) ∨ (¬ i ≤ n ∧ y = 0)
  have dd : 𝚺ᴬ₀.DefinableRel₃ D := by unfold D; definability
  have ex (t i : V) : ∃! y, y < p ∧ D t i y := by
    by_cases hi : i ≤ n
    · simpa only [D, hi, true_and, not_true_eq_false, false_and, or_false] using
        (show ∃! y, y < p ∧ I t i y from (it t).total 0 i hi _ (start t))
    · exact ⟨0, ⟨hp.range_pos, Or.inr ⟨hi,rfl⟩⟩,fun _ e => (e.2.resolve_left (fun k => hi k.1)).2⟩
  obtain ⟨U,bu,du,spec⟩ := choose_table ex
  have ok (t i : V) (hi : i ≤ n) : I t i (U t i) := ((spec t i).2.resolve_right (fun k => k.1 hi)).2
  refine ⟨U,bu,du,fun t i => (spec t i).1,?_,?_⟩
  · intro t
    exact ((it t).total 0 0 (Arithmetic.zero_le _) _ (start t)).unique
      ⟨(spec t 0).1,ok _ _ (Arithmetic.zero_le _)⟩ ⟨start t,(it t).zero 0 _ (start t)⟩
  · intro t i hi
    have le := succ_le_iff_lt.mpr hi
    have hu := (spec t i).1
    have e : R t (0+i) (U t i) (step t i (U t i)) := by rw [zero_add]; exact Or.inl ⟨hi,rfl⟩
    exact ((it t).total 0 _ le _ (start t)).unique ⟨(spec t _).1,ok _ _ le⟩
      ⟨closed _ _ hi _ hu, (it t).step 0 _ hi _ (start t) _ hu _ (closed _ _ hi _ hu) (ok t i hi.le) e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
