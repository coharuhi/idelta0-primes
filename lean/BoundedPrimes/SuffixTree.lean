import BoundedPrimes.AdditiveCounting

/-! Canonical suffix representatives for (9). The low j bits of an argument at level j are irrelevant. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N D W j y z : V} {A : V → Prop} {r : V → V → V}

def SameSuffix (n j y z : V) : Prop :=
  ∀ i < n, j ≤ i → (digit i y = 1 ↔ digit i z = 1)

def SuffixOnly (n N : V) (r : V → V → V) : Prop :=
  ∀ j ≤ n, ∀ y < N, ∀ z < N, SameSuffix n j y z → r j y = r j z

def ClearLow (n N j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ j ≤ i ∧ digit i y = 1

theorem clear_exists (hn : Exponential n N) (j y : V) : ∃! z, ClearLow n N j y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun i => j ≤ i ∧ digit i y = 1) := by definability
  exact bit_comprehension (P := fun i => j ≤ i ∧ digit i y = 1) hn

noncomputable def clearLow (hn : Exponential n N) (j y : V) :=
  Classical.choose! (clear_exists hn j y)

lemma clear_spec (hn : Exponential n N) (j y : V) : ClearLow n N j y (clearLow hn j y) :=
  (Classical.choose!_eq_iff_right (clear_exists hn j y)).mp rfl

theorem clear_defined (hn : Exponential n N) : DefinableBoundedFunction₂ (clearLow hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₃ (fun z j y => ClearLow n N j y z) := by unfold ClearLow; definability
  exact ⟨⟨&N,fun v => (clear_spec hn (v 0) (v 1)).1.le⟩,
    d.of_iff (fun _ => Classical.choose!_eq_iff_right _)⟩

lemma clear_force (hn : Exponential n N) {b : Prop} (h : Force n j y z b) :
    Force n j (clearLow hn (j+1) y) (clearLow hn j z) b := by
  intro i hi
  rw [(clear_spec hn _ _).2 i hi,(clear_spec hn _ _).2 i hi,h i hi]
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l.not_ge,l.ne,(l.trans (lt_add_one j)).not_ge]
  · simp
  · simp [l.le,l.ne',succ_le_iff_lt.mpr l]

theorem Estimates.canonical (h : Estimates A n N D W r) (hn : Exponential n N) :
    ∃ t, Estimates A n N D W t ∧ SuffixOnly n N t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have := (clear_defined hn).1
  have := (clear_defined hn).2
  have d : DefinableBoundedFunction₂ (fun j y => r j (clearLow hn j y)) := by definability
  refine ⟨fun j y => r j (clearLow hn j y),⟨d.1,d.2,fun j hj _ _ => h.range j hj _ (clear_spec hn _ _).1,?_,?_⟩,?_⟩
  · intro y hy
    have e : clearLow hn 0 y = y := (clear_exists hn 0 y).unique (clear_spec hn _ _)
      ⟨hy,fun i _ => by simp⟩
    rw [e,h.leaves y hy]
  · intro j hj y _ l _ u _ hl hu
    exact h.step j hj _ (clear_spec hn _ _).1 _ (clear_spec hn _ _).1 _ (clear_spec hn _ _).1
      (clear_force hn hl) (clear_force hn hu)
  · intro j _ y _ z _ same
    apply congrArg (r j)
    apply word_ext hn (clear_spec hn _ _).1 (clear_spec hn _ _).1
    intro i hi
    rw [(clear_spec hn _ _).2 i hi,(clear_spec hn _ _).2 i hi]
    exact and_congr_right (same i hi)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
