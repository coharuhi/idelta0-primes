import BoundedPrimes.SharedMixing

/-! The complement of a tree has the same denominator and the same step error. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

lemma apart_complement (eq : x+u = y+v) (h : ¬ Apart d x y) : ¬ Apart d u v := by
  have g : x ≤ y+d := le_of_not_gt fun bad => h (.inl bad)
  have f : y ≤ x+d := le_of_not_gt fun bad => h (.inr bad)
  have l : u ≤ v+d := le_of_balance f (by
    calc
      _ = x+u+d := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl)
  have r : v ≤ u+d := le_of_balance g (by
    calc
      _ = y+v+d := by ac_rfl
      _ = _ := by rw [← eq]; ac_rfl)
  exact fun bad => bad.elim l.not_gt r.not_gt

theorem Estimates.relabel (h : Estimates A n N D W P)
    (eq : ∀ y < N, A y ↔ C y) : Estimates C n N D W P :=
  ⟨h.bounded,h.formula,h.range,fun y hy => by rw [h.leaves _ hy,eq y hy],h.step⟩

theorem Estimates.complement (h : Estimates A n N D W P) :
    Estimates (fun y => ¬ A y) n N D W (fun j y => D-P j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have g : DefinableBoundedFunction₂ (fun j y => D-P j y) := by definability
  refine ⟨g.1,g.2,fun _ _ _ _ => sub_le_self _ _,?_,?_⟩
  · intro y hy
    by_cases a : A y <;> simp [h.leaves _ hy,truthBit,a]
  intro j hj y hy a ha b hb u v
  have e (i : V) (hi : i ≤ n) (x : V) (hx : x < N) :
      W*P i x + W*(D-P i x) = W*D := by
    rw [← mul_add,add_comm,sub_add_self_of_le (h.range i hi x hx)]
  apply apart_complement _ (h.step j hj y hy a ha b hb u v)
  rw [← mul_add,e _ (succ_le_iff_lt.mpr hj) _ hy,two_mul,add_add_add_comm (W*P j a),
    e j hj.le a ha,e j hj.le b hb]

theorem full_tree (n N D W : V) : Estimates (fun _ => True) n N D W (fun _ _ => D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : DefinableBoundedFunction₂ (fun (_ _ : V) => D) := by definability
  refine ⟨g.1,g.2,fun _ _ _ _ => le_rfl,by simp [truthBit],?_⟩
  intro j _ y _ a _ b _ _ _
  rw [two_mul (W*D)]
  exact fun bad => bad.elim le_self_add.not_gt le_self_add.not_gt

theorem FamilyTree.complement (h : FamilyTree X n N c D W G)
    (eq : ∀ i < c, ∀ y < N, (¬X i y) ↔ Y i y) :
    FamilyTree Y n N c D W (fun i j y => D-G i j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  refine ⟨by definability,?_⟩
  intro i hi
  exact ⟨(h.2 i hi).1.complement.relabel (eq i hi),
    fun j hj y hy z hz e => congrArg (D-·) ((h.2 i hi).2 j hj y hy z hz e)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
