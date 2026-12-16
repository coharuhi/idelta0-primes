import BoundedPrimes.LK.Summation

/-!
Bounded formulas for the definitions in lk/certs/rules.dag. We use the
same syntax construction for both the arithmetic and the oracle language.
The width and capacity parameters of an interval are not extra symbols.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Λ : Language} [Λ.ORing]

def dyF : Semiformula Λ ℕ 1 :=
  “z. 0 < z ∧ ∀ a <⁺ z, ∀ c <⁺ z, a*c = z → 1 < a → ∃ k <⁺ a, k+k = a”

def rankF : Semiformula Λ ℕ 4 :=
  “B b i z. !dyF z ∧ ∃ w <⁺ z, z+w = 1+B*w ∧ ∃ j <⁺ z, w = b*j+i”

def readF : Semiformula Λ ℕ 6 :=
  “B U b c i v. ∃ z <⁺ U, (!rankF B b i z ∧ ∀ r < z, ¬!rankF B b i r) ∧
    ∃ q <⁺ c, ¬(c < z*(B*q+v)) ∧ c < z*(B*q+v+1)”

def seedF (W : Semiformula Λ ℕ 2) : Semiformula Λ ℕ 7 :=
  “h B U b s t v. (s < t → !W s v) ∧ (s < t ∨ v = 0)”

def growF (P : Semiformula Λ ℕ 7) (L : Semiterm Λ ℕ 1) : Semiformula Λ ℕ 7 :=
  “h B U b s t v. (h < h+1 → ∃ c < B*U,
    !readF B U b c 0 0 ∧ (∀ i < h, ∃ x < B, ∃ y < B,
      !readF B U b c i x ∧ !readF B U b c (i+1) y ∧
      ∀ u < B, (∃ a <⁺ (s+i*(!L h)), a = s+i*(!L h) ∧ !P h B U b a t u) → y = x+u) ∧
    !readF B U b c h v) ∧ (h < h+1 ∨ v = 0)”

def scale : ℕ → Semiterm Λ ℕ 1
  | 0 => #0
  | d+1 => ‘!!(scale d) * !!(scale d)’

def passF : ℕ → Semiformula Λ ℕ 7 → Semiterm Λ ℕ 1 → Semiformula Λ ℕ 7
  | 0, P, L => growF P L
  | d+1, P, L => passF d (passF d P L) ‘!!(scale d) * !!L’

def graphF (W : Semiformula Λ ℕ 2) (d : ℕ) : Semiformula Λ ℕ 7 :=
  “h B U b N t v. ∃ a <⁺ t, a = t ∧ (a < N+1 → !(passF d (seedF W) ‘1’) h B U b 0 a v) ∧
    (a < N+1 ∨ v = 0)”

theorem pass_bounded {P : Semiformula Λ ℕ 7} (hp : ℬ[<, Λ].Hierarchy 𝚺 0 P)
    (d : ℕ) (L : Semiterm Λ ℕ 1) : ℬ[<, Λ].Hierarchy 𝚺 0 (passF d P L) := by
  induction d generalizing P L with
  | zero =>
    have hr : ℬ[<, Λ].Hierarchy 𝚺 0 (readF (Λ := Λ)) := by
      simp [readF,rankF,dyF,Bounding.Hierarchy.pi_zero_iff_sigma_zero]
    simp [passF,growF,hr,hp,Bounding.Hierarchy.pi_zero_iff_sigma_zero]
  | succ d ih =>
    rw [passF]
    exact ih (ih hp _) _

theorem graph_bounded {W : Semiformula Λ ℕ 2} (hw : ℬ[<, Λ].Hierarchy 𝚺 0 W) (d : ℕ) :
    ℬ[<, Λ].Hierarchy 𝚺 0 (graphF W d) := by
  have hs : ℬ[<, Λ].Hierarchy 𝚺 0 (seedF W) := by simp [seedF,hw]
  simp [graphF,pass_bounded hs]

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
  [Tarski.Structure Λ V] [Tarski.Structure.ORing Λ V]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

lemma eval_dyF (v : Fin 1 → V) (e : ℕ → V) : (dyF (Λ := Λ)).Eval v e ↔ Dy (v 0) := by
  simp [dyF,Dy,lt_succ_iff_le]

lemma eval_rankF (v : Fin 4 → V) (e : ℕ → V) :
    (rankF (Λ := Λ)).Eval v e ↔ Rank (v 0) (v 1) (v 2) (v 3) := by
  simp [rankF,Rank,eval_dyF,Semiformula.eval_substs,lt_succ_iff_le]

lemma eval_readF (v : Fin 6 → V) (e : ℕ → V) :
    (readF (Λ := Λ)).Eval v e ↔ Read (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp [readF,Read,eval_rankF,Semiformula.eval_substs,lt_succ_iff_le]

lemma eval_growF (P : Semiformula Λ ℕ 7) (L : Semiterm Λ ℕ 1) (h B U b s t v : V) (e : ℕ → V) :
    (growF P L).Eval ![h,B,U,b,s,t,v] e ↔
    Grow (fun a t u => P.Eval ![h,B,U,b,a,t,u] e) h B U b (L.val ![h] e) s t v := by
  simp [growF,Grow,Tape,AddRow,eval_readF,Semiformula.eval_substs,Semiterm.val_substs,
    Matrix.comp_vecCons'',lt_succ_iff_le,and_assoc]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma val_scale (d : ℕ) (h : V) (e : ℕ → V) :
    (scale (Λ := Λ) d).val ![h] e = factor h d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [scale,factor,ih]

lemma eval_passF (d : ℕ) (P : Semiformula Λ ℕ 7) (L : Semiterm Λ ℕ 1)
    (h B U b s t v : V) (e : ℕ → V) :
    (passF d P L).Eval ![h,B,U,b,s,t,v] e ↔
      pass h B U b d (fun a t u => P.Eval ![h,B,U,b,a,t,u] e) (L.val ![h] e) s t v := by
  induction d generalizing P L s t v with
  | zero => exact eval_growF P L h B U b s t v e
  | succ d ih =>
    rw [passF,pass,ih]
    simp [ih,val_scale]

theorem eval_graphF (W : Semiformula Λ ℕ 2) (d : ℕ) (h B U b N t v : V) (e : ℕ → V) :
    (graphF W d).Eval ![h,B,U,b,N,t,v] e ↔
    Graph (fun i r => W.Eval ![i,r] e) d h B U b N t v := by
  simp [graphF,Graph,Finish,Semiformula.eval_substs,Matrix.comp_vecCons'',eval_passF,
    seedF,lt_succ_iff_le]
  intro
  rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum
