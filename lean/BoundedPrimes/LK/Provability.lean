import BoundedPrimes.LK.Formulas
import BoundedPrimes.Relativized.Interpretation
import BoundedPrimes.Schema

/-!
Provability of each conditional summation schema. This is a separate
first-order proof in Foundation. No assertion about parsing an LK file,
translating a proof DAG or the number of primitive LK steps is made here.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Relativized

variable {Λ : Language} [Λ.ORing]

/-- The order of hypotheses and conclusions follows schema.py and wide_schema.py.
Free parameters of W are subsequently closed universally. -/
def rule (W : Semiformula Λ ℕ 2) (d : ℕ) : Formula Λ ℕ :=
  let R := graphF W d
  let H : Semiterm Λ ℕ 1 := scale d
  “∀ h, ∀ B, ∀ U, ∀ b, ∀ N, ∀ K,
    h < b → B = b+1 → !dyF B → (∃ z <⁺ U, !rankF B b h z) → 1 < B →
    (∀ t, ∃ v < B, !W t v) →
    (∀ t, ∀ x < B, !W t x → ¬(K < x)) →
    (∀ t, ∀ x < B, ∀ y < B, !W t x → !W t y → x = y) →
    0 < h → (!H h)*K < B → ¬((!H h) < N) →
    (∀ t, ∃ v < B, !R h B U b N t v) ∧
    (∀ t, ∀ x < B, !R h B U b N t x → ¬(N*K < x)) ∧
    (∀ t, ∀ x < B, ∀ y < B, !R h B U b N t x → !R h B U b N t y → x = y) ∧
    (∀ p < B, !R h B U b N 0 p → p = 0) ∧
    ∀ t < N, ∀ p < B, !R h B U b N (t+1) p → ∀ q < B, !R h B U b N t q →
      ∀ u < B, !W t u → p = q+u”

def sentence (W : Semiformula Λ ℕ 2) (d : ℕ) : Sentence Λ :=
  .univCl (rule W d)

theorem models_sentence {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    [Tarski.Structure Λ V] [Tarski.Structure.ORing Λ V]
    (W : Semiformula Λ ℕ 2) (d : ℕ) :
    V↓[Λ] ⊧ sentence W d ↔ ∀ (e : ℕ → V) (h B U b N K : V),
      Room h B U b → Facts B K (fun t v => W.Eval ![t,v] e) →
      factor h d*K < B → N ≤ factor h d →
      Result (fun t v => W.Eval ![t,v] e)
        (Graph (fun t v => W.Eval ![t,v] e) d h B U b N) B N K := by
  simp [models_iff,Semiformula.eval_univCl,sentence,rule,Semiformula.eval_bexsLTSucc,
    Semiformula.eval_substs,Semiterm.val_substs,Matrix.comp_vecCons'',eval_dyF,eval_rankF,
    eval_graphF,val_scale,lt_succ_iff_le]
  constructor
  · intro hyp e h B U b N K H w fit len
    obtain ⟨z₀,hz,rz⟩ := H.witness
    obtain ⟨a,c,j,z,s⟩ := hyp e h B U b N K H.small H.base H.dy z₀ hz rz H.big
      w.1 w.2.1 w.2.2 H.pos fit len
    exact ⟨⟨a,c,j⟩,z,s⟩
  · intro hyp e h B U b N K a c j z hz rz l p q r g fit len
    obtain ⟨⟨ex,bd,un⟩,zero,step⟩ :=
      hyp e h B U b N K ⟨a,c,j,⟨z,hz,rz⟩,l,g⟩ ⟨p,q,r⟩ fit len
    exact ⟨ex,bd,un,zero,step⟩

/-- Each externally fixed depth and bounded oracle formula yields a derivation. -/
theorem provable {W : Semiformula lang ℕ 2} (hw : ℬ[<, lang].Hierarchy 𝚺 0 W) (d : ℕ) :
    theory ⊢ sentence W d := by
  apply (provable_iff _).mpr
  intro V _ _ _ _
  apply (models_sentence W d).mpr
  intro e h B U b N K H w fit len
  have hf : level.DefinableRel (fun t v => W.Eval ![t,v] e) := Bounding.definableRel_of_hierarchy hw e
  exact summation d H w fit len

/-- Arithmetic formulas give arithmetic proofs with no free predicate. -/
theorem idelta0 {W : ArithmeticSemiformula ℕ 2} (hw : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 W) (d : ℕ) :
    𝗜𝚫₀ ⊢ sentence W d := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_sentence W d).mpr
  intro e h B U b N K H w fit len
  let : Oracle V := ⟨fun _ _ => False⟩
  have empty : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop) := by
    change 𝚺ᴬ₀.Definable (fun _ : Fin 2 → V => False)
    infer_instance
  have sch := scheme_of_definable empty
  have hf : 𝚺ᴬ₀.DefinableRel (fun t v => W.Eval ![t,v] e) := Bounding.definableRel_of_hierarchy hw e
  exact summation d H w fit len

theorem sum_and_wide {W : Semiformula lang ℕ 2} (hw : ℬ[<, lang].Hierarchy 𝚺 0 W) :
    (theory ⊢ sentence W 17) ∧ (theory ⊢ sentence W 42) :=
  ⟨provable hw 17,provable hw 42⟩

theorem sum_and_wide_idelta0 {W : ArithmeticSemiformula ℕ 2} (hw : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 W) :
    (𝗜𝚫₀ ⊢ sentence W 17) ∧ (𝗜𝚫₀ ⊢ sentence W 42) :=
  ⟨idelta0 hw 17,idelta0 hw 42⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum
