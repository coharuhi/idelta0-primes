import BoundedPrimes.HybridFailure

/-!
Earlier generator bits depend only on an intersection of size below e
after the outside coordinates have been fixed. This is the dependency
claim before encoding the earlier output tables in §6.1.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {t w M N n e j l x y r : V} {s : V → V → V} {P A : V → Prop}

/-- At most u positions of the current input are read by an earlier bit.
The conclusion compares arbitrary seeds with the same outside fixing. -/
theorem Design.earlier (h : Design n w t e s) (hj : j < n) (hl : l < j)
    (P : V → Prop) (M : V) :
    ∃ u < e, CountOf w (Common s w j l) u ∧
      ∀ x y, Outside (s j) w t x y →
        (∀ k < w, Common s w j l k → digit (s j k) x = digit (s j k) y) →
        (OutputBit s P w M x l ↔ OutputBit s P w M y l) := by
  obtain ⟨u, hu, count⟩ := h.small j hj l hl
  refine ⟨u, hu, count, ?_⟩
  intro x y off agree
  have eq (i : V) (hi : i < w) : digit (s l i) x = digit (s l i) y := by
    by_cases inSet : ∃ k < w, s j k = s l i
    · obtain ⟨k, hk, e'⟩ := inSet
      have v := agree k hk ⟨i, hi, e'⟩
      rwa [e'] at v
    · exact off _ ((h.positions l (hl.trans hj)).inside i hi) inSet
  have same (u : V) : Restricted s w M x l u ↔ Restricted s w M y l u := by
    unfold Restricted
    apply and_congr_right
    intro _
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [eq i hi]))
  simp only [OutputBit, same]

/-- Force position j to a chosen truth value and preserve every other bit. -/
def Force (n j y z : V) (b : Prop) : Prop :=
  ∀ i < n, digit i z = 1 ↔ (i = j ∧ b) ∨ (i ≠ j ∧ digit i y = 1)

theorem force_exists (hn : Exponential n N) (j y : V) (b : Prop) :
    ∃! z, z < N ∧ Force n j y z b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => (i = j ∧ b) ∨ (i ≠ j ∧ digit i y = 1)
  have d : 𝚺ᴬ₀.DefinablePred F := by
    by_cases hb : b <;> simp only [F, hb, and_true, and_false, false_or] <;> definability
  exact bit_comprehension (P := F) hn

theorem hybrid_force {z v : V} {b : Prop} (h : Force n j y z b)
    (hit : OutputBit s P w M r j ↔ b) :
    Hybrid s P n w N M (j+1) y r v ↔ Hybrid s P n w N M j z r v := by
  unfold Hybrid
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l, l.trans (lt_add_one j)]
  · simp [h i hi, hit]
  · have ne := (succ_le_iff_lt.mpr l).not_gt
    simp [ne, l.not_gt, h i hi, l.ne']

theorem seed_test_split {y₀ y₁ : V} (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    (¬OutputBit s P w M r j →
      (SeedTest s P A n w N M (j+1) y r ↔ SeedTest s P A n w N M j y₀ r)) ∧
    (OutputBit s P w M r j →
      (SeedTest s P A n w N M (j+1) y r ↔ SeedTest s P A n w N M j y₁ r)) := by
  constructor
  · intro no
    simp only [SeedTest, hybrid_force h₀ (iff_false_intro no)]
  · intro yes
    simp only [SeedTest, hybrid_force h₁ (iff_true_intro yes)]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
