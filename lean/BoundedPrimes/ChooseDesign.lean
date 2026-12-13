import BoundedPrimes.ListFormula

/-!
Select the least passing code. Once X,w,n and the alphabet are fixed,
neither the design nor an auxiliary rank function is a free parameter.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q w n B e z : V}

def Chosen (X k Q w n e B z : V) : Prop :=
  B ≤ X ∧ Exponential (k*w) B ∧
  (∃ T ≤ X, Exponential (k*w*n) T ∧ z < T) ∧
  ListOK k Q w n B e z ∧ ∀ y < z, ¬ListOK k Q w n B e y

def chosenFormula (a : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X k Q w n e B z. B < X + 1 ∧ !exponentialDef (k*w) B ∧
    (∃ T <⁺ X, !exponentialDef (k*w*n) T ∧ z < T) ∧
    !(listFormula a) X k Q w n B e z ∧
    ∀ y < z, ¬!(listFormula a) X k Q w n B e y”

theorem chosen_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (chosenFormula a) := by
  simp [chosenFormula, list_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_chosenFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n e B z : V) (env : ℕ → V) :
    (chosenFormula a).Eval ![X,k,Q,w,n,e,B,z] env ↔ Chosen X k Q w n e B z := by
  simp [chosenFormula, Semiformula.eval_substs, Matrix.comp_vecCons'',
    eval_listFormula h short, Chosen, le_iff_lt_succ]

theorem Chosen.unique {C y : V} (h : Chosen X k Q w n e B z)
    (g : Chosen X k Q w n e C y) : C = B ∧ y = z := by
  have eq := g.2.1.uniq h.2.1
  subst C
  exact ⟨rfl, le_antisymm (le_of_not_gt (fun l => g.2.2.2.2 _ l h.2.2.2.1))
    (le_of_not_gt (fun l => h.2.2.2.2 _ l g.2.2.2.1))⟩

theorem Chosen.design (h : Chosen X k Q w n e B z) (hq : Exponential k Q) :
    Design n w (w*Q) e (wordSets k Q w B z) :=
  (list_iff_design hq).mp h.2.2.2.1

theorem choose_design {p : ℕ} {L : V} (room : CountRoom X (2*p)) (kp : 0 < k)
    (hq : Exponential k Q) (sz : FirstSizes X L n w k Q e p) :
    w ≤ (log X)^(2*p) ∧
    ∃ B ≤ X, ∃ z < X, Chosen X k Q w n e B z ∧
      ∀ C ≤ X, ∀ y < X, Chosen X k Q w n e C y → C = B ∧ y = z := by
  obtain ⟨B, hb, bound, T, lt, ht, v, lv, good⟩ := sz.codes
  have short : w ≤ (log X)^(2*p) :=
    (le_mul_self_of_pos_left kp).trans (hb.lt.le.trans bound)
  have lim := (short_lt room.pos room.cutoff_le bound).le
  have d := list_definable room short k Q n B e
  obtain ⟨z, hz, least⟩ := ISigma0.least_number d (x := v) ((list_iff_design hq).mpr good)
  have l : z < T := lt_of_le_of_lt (le_of_not_gt (fun h => least v h
    ((list_iff_design hq).mpr good))) lv
  have chosen : Chosen X k Q w n e B z := ⟨lim, hb, ⟨T, lt, ht, l⟩, hz, least⟩
  exact ⟨short, B, lim, z, lt_of_lt_of_le l lt, chosen, fun _ _ _ _ => chosen.unique⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
