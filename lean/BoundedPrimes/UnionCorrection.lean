import BoundedPrimes.Marginal

/-! Two-term inclusion-exclusion for a short list. Charge every hit except one to an ordered collision. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

def DoubleHit (q : V) (A : V → Prop) (p : V) : Prop :=
  p%q ≠ p/q ∧ A (p%q) ∧ A (p/q)

lemma double_hit_defined (q : V) (dA : 𝚺ᴬ₀.DefinablePred A) :
    𝚺ᴬ₀.DefinablePred (DoubleHit q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold DoubleHit
  definability

theorem Brief.bonferroni (lq : Brief q) (dA : 𝚺ᴬ₀.DefinablePred A)
    (B : Prop) (into : ∀ i < q, A i → B) :
    tally q A ≤ truthBit B + tally (q*q) (DoubleHit q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  by_cases hit : ∃ j < q, A j
  · obtain ⟨j,hj,h⟩ := hit
    have d := double_hit_defined q dA
    have df := bit_defined (DoubleHit q A)
    let f := fun j i => (truthBit (DoubleHit q A (i+q*j)) : V)
    have dP : 𝚺ᴬ₀.DefinableRel (fun j i => DoubleHit q A (i+q*j)) := by definability
    have dm : DefinableBoundedFunction₂ f := bit_matrix _
    have e := lq.unpack lq df dm (fun _ _ _ _ => rfl)
    have g : total q (f j) ≤ tally (q*q) (DoubleHit q A) := by
      unfold tally
      rw [e]
      exact (lq.tot (lq.family dm)).entry_le hj
    have t : tally q A ≤ 1 + total q (f j) := by
      apply (lq.choose_count A).mono ((count_singleton hj).add (lq.tot (matrix_row dm j)))
      intro i hi
      by_cases eq : i = j
      · subst i
        simp [truthBit,h]
      · by_cases a : A i
        · simp only [f,DoubleHit,low_pack hi,high_pack hi]
          simp [truthBit,eq,a,h]
        · simp [truthBit,a]
    rw [show (truthBit B : V) = 1 by simp [truthBit,into j hj h]]
    exact t.trans (add_le_add_right g _)
  · have miss : ∀ i < q, ¬ A i := fun i hi h => hit ⟨i,hi,h⟩
    have e : tally q A = 0 := (count_none miss).total_eq
    rw [e]
    exact Arithmetic.zero_le _

lemma root_precision (pw : 0 < W) (prec : n*K ≤ W)
    (h : W*x ≤ W*y+n*(c*D)) : K*x ≤ K*y+c*D := by
  have a : K*(W*x) ≤ K*(W*y+n*(c*D)) := Arithmetic.mul_le_mul_left h
  have g : n*K*(c*D) ≤ W*(c*D) := Arithmetic.mul_le_mul_right prec
  apply (mul_le_mul_iff_right₀ pw).mp
  exact le_of_balance (add_le_add a g) (by grind only)

theorem root_union (hn : Exponential n N) (lq : Brief q) (pw : 0 < W) (prec : n*K ≤ W)
    (dx : 𝚺ᴬ₀.DefinableRel X) (into : ∀ i < q, ∀ y < N, X i y → A y)
    (cover : Estimates A n N D W P) (hits : FamilyTree X n N q D W G)
    (pairs : FamilyTree (fun p y => DoubleHit q (fun i => X i y) p) n N (q*q) D W G') :
    K*total q (fun i => G i n 0) ≤
      K*(P n 0+total (q*q) (fun p => G' p n 0))+(q+(1+q*q))*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : 𝚺ᴬ₀.DefinableRel (fun p y => DoubleHit q (fun i => X i y) p) := by
    unfold DoubleHit
    definability
  have rhs := cover.mean_tree.add (pairs.aggregate (lq.mul lq) dp)
  have e := (hits.aggregate lq dx).compare rhs hn (a := 0) (by
    intro y hy
    have dA : 𝚺ᴬ₀.DefinablePred (fun i => X i y) := by definability
    have base := lq.bonferroni dA (A y) (fun i hi => into i hi y hy)
    rw [add_zero,← mul_add]
    exact Arithmetic.mul_le_mul_left base) le_rfl _ hn.range_pos
  rw [zero_add,← mul_add] at e
  apply root_precision pw prec
  rwa [show (q+(1+q*q))*D = q*D+(D+q*q*D) by grind only]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
