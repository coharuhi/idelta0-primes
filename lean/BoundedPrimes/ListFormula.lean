import BoundedPrimes.CountFormula
import BoundedPrimes.FirstPass

/-! A bounded test on a candidate list. Its semantic specification
is exactly the intersection requirement on the corresponding graph sets. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q w n B e z : V}

def ListOK (k Q w n B e z : V) : Prop :=
  ∀ j < n, ∀ l < j, ∃ u < e, CountOf w
    (Agrees k Q (slot (k*w) B z l) (slot (k*w) B z j)) u

def listFormula (a : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X k Q w n B e z. ∀ j < n, ∀ l < j, ∃ u < e,
    ∃ x <⁺ z, !symbolFormula x (k*w) B z l ∧
    ∃ y <⁺ z, !symbolFormula y (k*w) B z j ∧
    !(agreementFormula a) k Q x y X w u”

theorem list_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (listFormula a) := by
  simp [listFormula, symbol_bounded, agreement_bounded]

theorem eval_listFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n B e z : V) (env : ℕ → V) :
    (listFormula a).Eval ![X,k,Q,w,n,B,e,z] env ↔ ListOK k Q w n B e z := by
  simp [listFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', eval_symbolFormula, slot_le,
    eval_agreementFormula h short, ListOK]

theorem list_definable (h : CountRoom X a) (short : w ≤ (log X)^a) (k Q n B e : V) :
    𝚺ᴬ₀.DefinablePred (ListOK k Q w n B e) := by
  let ψ : ArithmeticSemiformula ℕ 1 := “z. !(listFormula a) &0 &1 &2 &3 &4 &5 &6 z”
  have hd : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ := by simp [ψ, list_bounded]
  let env : ℕ → V := X :>ₙ k :>ₙ Q :>ₙ w :>ₙ n :>ₙ B :>ₙ e :>ₙ (fun _ => 0)
  apply (Bounding.definablePred_of_hierarchy hd env).of_iff
  intro v
  have E₀ : env 0 = X := rfl
  have E₁ : env 1 = k := rfl
  have E₂ : env 2 = Q := rfl
  have E₃ : env 3 = w := rfl
  have E₄ : env 4 = n := rfl
  have E₅ : env 5 = B := rfl
  have E₆ : env 6 = e := rfl
  simp [ψ, Semiformula.eval_substs, Matrix.comp_vecCons'', E₀, E₁, E₂, E₃, E₄, E₅, E₆, eval_listFormula h short]

lemma common_iff_agree (hq : Exponential k Q) (j l : V) {i : V} (hi : i < w) :
    Common (wordSets k Q w B z) w j l i ↔
      Agrees k Q (slot (k*w) B z l) (slot (k*w) B z j) i := by
  constructor
  · rintro ⟨v, _, h⟩
    unfold wordSets graphSet at h
    obtain ⟨rfl, e'⟩ := (graph_eq (slot_lt hq _ _) (slot_lt hq _ _)).mp h
    exact e'
  · intro h
    refine ⟨i, hi, ?_⟩
    exact congrArg (fun y => i*Q+y) h

theorem list_iff_design (hq : Exponential k Q) :
    ListOK k Q w n B e z ↔ Design n w (w*Q) e (wordSets k Q w B z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · intro ok
    let f := fun j => slot k Q (slot (k*w) B z j)
    have d : DefinableBoundedFunction₂ f := by unfold f; definability
    have := d.1
    have := d.2
    exact graph_design (f := f) (fun _ _ _ _ => slot_lt hq _ _) ok
  · intro good j hj l hl
    obtain ⟨u, hu, count⟩ := good.small j hj l hl
    exact ⟨u, hu, Sums.congr count (fun _ hi =>
      congrArg truthBit (propext (common_iff_agree hq j l hi)))⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
