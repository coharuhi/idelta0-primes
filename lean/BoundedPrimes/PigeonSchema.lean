import BoundedPrimes.RelationalPigeonhole
import BoundedPrimes.Schema
import BoundedPrimes.IterationFormula

/-! The first-order schema (A). Universal closure binds every parameter of the given graph. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]


def pigeonFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticFormula ℕ :=
  “∀ m, ∀ b, ∀ X, ∀ H, !logDef H X →
      (∀ x < m, ∃ y < b, !φ x y) →
      (∀ x < m, ∀ z < m, ∀ y < b, !φ x y → !φ z y → x = z) →
      !(powerTerm d) H * m < (!(powerTerm d) H + 1) * b + 1”

def pigeonSentence (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSentence :=
  .univCl (pigeonFormula φ d)

theorem models_pigeonSentence_iff (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    V↓[ℒₒᵣ] ⊧ pigeonSentence φ d ↔ ∀ (e : ℕ → V) (m b X : V),
      (∀ x < m, ∃ y < b, φ.Eval ![x,y] e) →
      (∀ x < m, ∀ z < m, ∀ y < b, φ.Eval ![x,y] e → φ.Eval ![z,y] e → x = z) →
      (log X)^d*m ≤ ((log X)^d+1)*b := by
  simp [models_iff, Semiformula.eval_univCl, pigeonSentence, pigeonFormula,
    Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    ← le_iff_lt_succ]

theorem pigeon_provable {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚺₀ ⊢ pigeonSentence φ d := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_pigeonSentence_iff φ d).mpr
  intro e m b X total disjoint
  exact relational_weak_pigeonhole (Bounding.definableRel_of_hierarchy hφ e)
    total disjoint X d

theorem pigeon_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ pigeonSentence φ d :=
  (idelta0_iff_isigma0 _).mpr (pigeon_provable hφ d)

def doublePigeon (φ : ArithmeticSemiformula ℕ 2) : ArithmeticSentence :=
  .univCl “∀ b, 0 < b →
    (∀ x < b+b, ∃ y < b, !φ x y) →
    ∃ x < b+b, ∃ z < b+b, ∃ y < b, !φ x y ∧ !φ z y ∧ x ≠ z”

theorem double_pigeonhole_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ doublePigeon φ := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  simp [models_iff, doublePigeon, Semiformula.eval_univCl, Semiformula.eval_substs]
  intro e b pos total
  by_contra bad
  have disjoint : ∀ x < b+b, ∀ z < b+b, ∀ y < b,
      φ.Eval ![x,y] e → φ.Eval ![z,y] e → x=z := by
    intro x hx z hz y hy a c
    by_contra ne
    exact bad ⟨x,hx,z,hz,y,hy,a,c,ne⟩
  obtain ⟨_,cf⟩ := relational_compression (Bounding.definableRel_of_hierarchy hφ e) total disjoint
  have h := weak_pigeonhole cf (standard_brief 2)
  rw [Nat.cast_ofNat] at h
  exact (lt_add_of_pos_right ((2+1)*b) pos).not_ge
    ((show (2+1)*b+b = 2*(b+b) by grind only).le.trans h)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
