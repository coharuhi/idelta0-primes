import BoundedPrimes.ShortTotal

/-! Keep the ambient bound as a free variable in the short sum formula. This permits dependence on a summation parameter. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


private def fixArg (φ : ArithmeticSemiformula ℕ 3) : ArithmeticSemiformula ℕ 2 :=
  “i v. !(Rew.shift ▹ φ) &0 i v”

theorem parameter_formula {F : V → V → V → Prop} [hF : 𝚺ᴬ₀.DefinableRel₃ F]
    (d : ℕ) :
    𝚺ᴬ₀.DefinableRel₄ (fun t Z i y => PolySum (F t) d 0 Z i y) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : ArithmeticSemiformula ℕ 3),
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ ∧ F = fun t i v => φ.Eval ![t,i,v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t i v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  have hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (fixArg φ) := by simp [fixArg, hφ]
  have hd := poly_bounded hs d 0
  let ψ : ArithmeticSemiformula ℕ 4 := “t Z i y. !(expose (polyFormula (fixArg φ) d 0)) t Z i y”
  have he : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ := by simp [ψ,hd]
  apply (Bounding.definable_of_hierarchy he e).of_iff
  intro v
  simp [ψ,eval_expose, eval_polyFormula, fixArg, Matrix.comp_vecCons'']

theorem parameter_majorant {q : V → V → V} (bd : Bounded₂ q) (X n : V) :
    ∃ B : V → V, DefinableBoundedFunction₁ B ∧
      ∀ t, X ≤ B t ∧ ∀ i < n, q t i < B t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨t,ht⟩ := bd
  let T : ArithmeticSemiterm V 1 := Rew.subst ![#0,&n] t
  let A := fun x => T.val ![x] id
  have da : DefinableBoundedFunction₁ A := by
    apply (DefinableBoundedFunction.term T).of_iff
    intro v
    unfold A
    rw [show ![v 0] = v by funext i; cases i using Fin.cases <;> simp]
  have := da.1
  have := da.2
  refine ⟨fun x => X+A x+1, by definability,fun x => ⟨le_trans le_self_add le_self_add,?_⟩⟩
  intro i hi
  apply lt_succ_iff_le.mpr
  apply le_trans _ le_add_self
  apply le_trans (ht ![x,i])
  have e : A x = t.val ![x,n] id := by
    simp [A,T,Semiterm.val_substs,Matrix.comp_vecCons'']
  rw [e]
  apply Tarski.Structure.Monotone.term_monotone t _ (fun _ => le_rfl)
  intro k
  exact Fin.cases le_rfl (fun k => Fin.cases hi.le (fun j => Fin.elim0 j) k) k

end FFL.FirstOrder.Arithmetic.BoundedPrimes
