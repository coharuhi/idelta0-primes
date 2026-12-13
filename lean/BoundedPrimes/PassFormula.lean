import BoundedPrimes.ChooseDesign

/-!
The output of the first design in a bounded formula. It gives the seed
and table budgets and exactly one pair consisting of the word-space
size and the code of the list.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p : ℕ} {X k Q w n L e : V}

def FirstResult (X L k Q w n e : V) (p : ℕ) : Prop :=
  w ≤ (log X)^(2*p) ∧ w*Q ≤ L*(p : V) ∧
  (∃ S ≤ (log X)^(2*p), Exponential (w*Q) S) ∧
  (∃ E ≤ X, Exponential e E ∧ (n*E)^3 ≤ (log X)^2) ∧
  ∃ B ≤ X, ∃ z < X, Chosen X k Q w n e B z ∧
    ∀ C ≤ X, ∀ y < X, Chosen X k Q w n e C y → C = B ∧ y = z

theorem first_result (room : CountRoom X (2*p)) (kp : 0 < k) (hq : Exponential k Q)
    (ew : e ≤ w) (sz : FirstSizes X L n w k Q e p) : FirstResult X L k Q w n e p := by
  obtain ⟨short, B, l, z, hz, ok, unique⟩ := choose_design room kp hq sz
  obtain ⟨E, pe, b⟩ := sz.table
  obtain ⟨S, ps, ls⟩ := sz.seeds
  have le : E ≤ X := (pe.monotone_le ok.2.1 (ew.trans (le_mul_self_of_pos_left kp))).trans l
  exact ⟨short, sz.length, ⟨S, ls, ps⟩, ⟨E, le, pe, b⟩, B, l, z, hz, ok, unique⟩

def resultFormula (p : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X H L k Q w n e.
    w < (!(powerTerm (2*p)) H) + 1 ∧ w*Q < L*↑p + 1 ∧
    (∃ S <⁺ (!(powerTerm (2*p)) H), !exponentialDef (w*Q) S) ∧
    (∃ E <⁺ X, !exponentialDef e E ∧ (n*E)*(n*E)*(n*E) < H*H+1) ∧
    ∃ B <⁺ X, ∃ z < X, !(chosenFormula (2*p)) X k Q w n e B z ∧
      ∀ C <⁺ X, ∀ y < X, !(chosenFormula (2*p)) X k Q w n e C y → C = B ∧ y = z”

theorem result_bounded (p : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (resultFormula p) := by
  simp [resultFormula, chosen_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_resultFormula (room : CountRoom X (2*p))
    (L k Q w n e : V) (env : ℕ → V) :
    (resultFormula p).Eval ![X,log X,L,k,Q,w,n,e] env ↔ FirstResult X L k Q w n e p := by
  have cube (y : V) : y^3 = y*y*y := by rw [pow_succ, sq]
  by_cases short : w ≤ (log X)^(2*p)
  · simp [resultFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', Semiterm.val_substs,
      val_powerTerm, numeral_eq_natCast, eval_chosenFormula room short, FirstResult,
      cube, sq, le_iff_lt_succ]
  · have ne := mt le_iff_lt_succ.mpr short
    simp [resultFormula, Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm,
      FirstResult, ne, short]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
