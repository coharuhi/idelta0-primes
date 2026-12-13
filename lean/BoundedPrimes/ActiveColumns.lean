import BoundedPrimes.ListInequality

/-! Restrict the four indicator matrices to the parameters for which a passing rival was selected. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}


noncomputable def activeBit (L : V → Prop) (T : V → V → Prop) (i j : V) : V :=
  truthBit (L j ∧ T i j)

lemma active_def (dL : 𝚺ᴬ₀.DefinablePred L) {T : V → V → Prop}
    (dT : 𝚺ᴬ₀.DefinableRel T) : DefinableBoundedFunction₂ (activeBit L T) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : 𝚺ᴬ₀.DefinableRel (fun i j => L j ∧ T i j) := by definability
  exact bit_matrix _

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma active_total {T : V → V → Prop} {j : V} (hj : L j) :
    total m (fun i => activeBit L T i j) = tally m (fun i => T i j) := by
  simp only [activeBit,hj,true_and,tally]

lemma inactive_total {T : V → V → Prop} {j : V} (hj : ¬ L j) :
    total m (fun i => activeBit L T i j) = 0 := by
  simp only [activeBit,hj,false_and,truthBit,ite_false]
  exact (sum_zero m).total_eq

lemma active_aligned {T G H : V → V → Prop}
    (active : CountOf n L N)
    (mode : ∀ i < m, (∀ j, G i j ↔ H i j) ∨
      ((∀ j, G i j ↔ T i j) ∧ (∀ j, H i j ↔ ¬ T i j)) ∨
      ((∀ j, G i j ↔ ¬ T i j) ∧ (∀ j, H i j ↔ T i j)))
    (r : Brief n) (dL : 𝚺ᴬ₀.DefinablePred L) (dt : 𝚺ᴬ₀.DefinableRel T) :
    Aligned m n N (activeBit L T) (activeBit L (fun i j => ¬ T i j))
      (activeBit L G) (activeBit L H) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : 𝚺ᴬ₀.DefinableRel (fun i j => ¬ T i j) := by definability
  intro i hi
  constructor
  · apply Sums.unique _ active
    apply ((r.tot (matrix_row (active_def dL dt) i)).add
      (r.tot (matrix_row (active_def dL dn) i))).congr
    intro j _
    by_cases h : L j <;> by_cases e : T i j <;> simp [activeBit,truthBit,h,e]
  · have eq {A B : V → V → Prop} (e : ∀ j, A i j ↔ B i j) :
        total n (activeBit L A i) = total n (activeBit L B i) := by
      exact congrArg (total n) (funext fun j => by simp only [activeBit,e])
    rcases mode i hi with a | ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl (eq a)
    · exact .inr (.inl ⟨eq a,eq b⟩)
    · exact .inr (.inr ⟨eq a,eq b⟩)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
