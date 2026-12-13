import BoundedPrimes.Design

/-! Uniform bounded syntax for a packed slot and for the indicator
that the i-th symbols of two packed words agree. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def dropFormula : ArithmeticSemiformula ℕ 3 :=
  “y z i. (∃ u <⁺ z, !exponentialDef i u ∧ !divDef y z u) ∨
    ((¬∃ u <⁺ z, !exponentialDef i u) ∧ y = 0)”

def symbolFormula : ArithmeticSemiformula ℕ 5 :=
  “y k Q z i. ∃ v <⁺ z, !dropFormula v z (k*i) ∧ !remDef y v Q”

def equalSymbol : ArithmeticSemiformula ℕ 5 :=
  “k Q x y i. ∃ v <⁺ x, !symbolFormula v k Q x i ∧ !symbolFormula v k Q y i”

def agreeBit : ArithmeticSemiformula ℕ 2 :=
  “i v. (v = 1 ∧ !equalSymbol &0 &1 &2 &3 i) ∨
    (v = 0 ∧ ¬!equalSymbol &0 &1 &2 &3 i)”

theorem symbol_bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 symbolFormula := by
  simp [symbolFormula, dropFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem agreeBit_bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 agreeBit := by
  simp [agreeBit, equalSymbol, symbol_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma drop_le (z i : V) : dropBits z i ≤ z := by
  rcases (drop_graph z i _).mp rfl with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

lemma slot_le (k Q z i : V) : slot k Q z i ≤ z :=
  (mod_le _ _).trans (drop_le z (k*i))

lemma eval_dropFormula (v : Fin 3 → V) (env : ℕ → V) :
    dropFormula.Eval v env ↔ v 0 = dropBits (v 1) (v 2) := by
  simp [dropFormula, Semiformula.eval_substs, drop_graph, ShiftValue]

theorem eval_symbolFormula (v : Fin 5 → V) (env : ℕ → V) :
    symbolFormula.Eval v env ↔ v 0 = slot (v 1) (v 2) (v 3) (v 4) := by
  simp [symbolFormula, Semiformula.eval_substs, eval_dropFormula, slot, drop_le]

lemma eval_equalSymbol (v : Fin 5 → V) (env : ℕ → V) :
    equalSymbol.Eval v env ↔ Agrees (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [equalSymbol, Semiformula.eval_substs, eval_symbolFormula, Agrees]
  intro h
  rw [h]
  exact slot_le _ _ _ _

theorem eval_agreeBit (k Q x y i v : V) (env : ℕ → V) :
    agreeBit.Eval ![i,v] (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) ↔
      v = truthBit (Agrees k Q x y i) := by
  by_cases h : Agrees k Q x y i <;>
    simp [agreeBit, eval_equalSymbol, Semiformula.eval_substs, truthBit, h]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
