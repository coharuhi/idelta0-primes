import BoundedPrimes.Exact
import BoundedPrimes.Discrepancy

/-!
The initial averaging tree is uniform in a predicate parameter. The number
of parameter values need not be short. At no point do we sum over them.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {t B X : V}

noncomputable def flag (P : V → V → Prop) := masked P (fun _ => 1)

lemma flag_spec (P : V → V → Prop) (i j : V) :
    flag P i j ≤ 1 ∧ (flag P i j = 1 ↔ P i j) ∧ (flag P i j = 0 ↔ ¬ P i j) := by
  by_cases h : P i j <;> simp [flag, masked, h]

theorem flag_defined (P : V → V → Prop) [𝚺ᴬ₀.DefinableRel P] :
    DefinableBoundedFunction₂ (flag P) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₁ (fun _ : V => (1 : V)) := by definability
  have := d.1
  have := d.2
  unfold flag
  exact ⟨inferInstance, inferInstance⟩

/-- A single bounded-definable function returns every node for every row.
Leaves are 0 or B according to P. The root is the unnormalized count. -/
theorem seed_trees (P : V → V → Prop) [𝚺ᴬ₀.DefinableRel P] (m : V)
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a 0 : V) ≤ log X)
    (len : B ≤ (log X)^a) :
    ∃ T : V → V → V, Bounded₂ T ∧ 𝚺ᴬ₀.DefinableFunction₂ T ∧ ∀ i < m,
      (∀ z, 0 < z → z < 2*B → T i z ≤ B) ∧
      (∀ y < B, (P i y → T i (B+y) = B) ∧ (¬P i y → T i (B+y) = 0)) ∧
      AverageTree B 0 (T i) ∧ Sums B (flag P i) (T i 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := (flag_defined P).1
  have := (flag_defined P).2
  have hx : 1 < X := lt_of_le_of_lt (pos_iff_one_le.mp pow.range_pos) (short_lt pos big len)
  have small (i : V) (_ : i < m) (y : V) (_ : y < B) : flag P i y < X^(0+1 : ℕ) := by
    simpa using lt_of_le_of_lt (flag_spec P i y).1 hx
  obtain ⟨R, _, _, h⟩ := uniform_sums pos big len small
  have d : DefinableBoundedFunction₂ (fun i z => node B (R i) z) := by
    unfold node mass
    definability
  refine ⟨fun i z => node B (R i) z, d.1, d.2, ?_⟩
  intro i hi
  dsimp only
  have hr := (h i hi).1
  refine ⟨fun _ => node_bound pow.range_pow2 hr (fun j _ => (flag_spec P i j).1), ?_, ?_, ?_⟩
  · intro j hj
    rw [node_leaf pow.range_pow2 hr hj]
    obtain ⟨_, hy, hn⟩ := flag_spec P i j
    exact ⟨fun s => by rw [hy.mpr s, mul_one], fun s => by rw [hn.mpr s, mul_zero]⟩
  · constructor <;> intro z hz lt <;> simp [node_step pow.range_pow2 hr hz lt]
  · rw [node_root hr]
    exact hr.sums

end FFL.FirstOrder.Arithmetic.BoundedPrimes
