import BoundedPrimes.ExactComparison

/-! Initial segments and points on a full cube. The length of the cube need not admit general exact summation. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma full_initial_count (ha : a ≤ N) : CountOf N (fun i => i < a) a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dg : 𝚺ᴬ₀.DefinableRel (fun z i => (i ≤ a ∧ z=i) ∨ (a<i ∧ z=a)) := by definability
  have d : 𝚺ᴬ₀.DefinableFunction₁ (fun i => min i a) := by
    apply dg.of_iff
    intro w
    rcases le_or_gt (w 1) a with l | l
    · simp [l,l.not_gt]
    · simp [l,l.not_ge,min_eq_right l.le]
  have db : Bounded₁ (fun i => min i a) := ⟨&a,fun w => min_le_right _ _⟩
  refine ⟨_,⟨db,d,by simp,?_⟩,min_eq_right ha⟩
  intro i _
  rcases lt_or_ge i a with l | l
  · rw [min_eq_left (succ_le_iff_lt.mpr l),min_eq_left l.le]
    simp [truthBit,l]
  · rw [min_eq_right (l.trans le_self_add),min_eq_right l]
    simp [truthBit,l.not_gt]

theorem initial_density (hn : Exponential n N) (ha : a ≤ N)
    (h : Estimates (fun i => i < a) n N D W r) (hr : SuffixOnly n N r) :
    ¬ Apart (n*(N*D)) (N*(W*r n 0)) ((W*D)*a) :=
  h.exact_count hr hn (full_initial_count ha)

theorem point_density (hn : Exponential n N) (ha : a < N)
    (h : Estimates (fun i => i = a) n N D W r) (hr : SuffixOnly n N r) :
    ¬ Apart (n*(N*D)) (N*(W*r n 0)) (W*D) := by
  simpa only [mul_one] using h.exact_count hr hn (count_singleton ha)

theorem subsingleton_density (hn : Exponential n N) (h : Estimates A n N D W r)
    (hr : SuffixOnly n N r) (thin : ∀ i < N, ∀ j < N, A i → A j → i=j) :
    N*(W*r n 0) ≤ W*D+n*(N*D) := by
  by_cases hit : ∃ i < N, A i
  · obtain ⟨a,ha,e⟩ := hit
    have cnt : CountOf N A 1 := by
      apply Sums.congr (count_singleton ha)
      intro i hi
      have eq : i = a ↔ A i := ⟨by rintro rfl; exact e,fun f => thin i hi a ha f e⟩
      exact congrArg _ (propext eq)
    have cap := h.exact_count hr hn cnt
    rw [mul_one] at cap
    exact le_of_not_gt fun bad => cap (.inl bad)
  · have cnt : CountOf N A 0 := (sum_zero N).congr (fun i hi => by
      simp [truthBit,show ¬ A i from fun e => hit ⟨_,hi,e⟩])
    have cap := h.exact_count hr hn cnt
    rw [mul_zero] at cap
    exact (le_of_not_gt (fun bad => cap (.inl bad))).trans
      (add_le_add_left (Arithmetic.zero_le _) _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
