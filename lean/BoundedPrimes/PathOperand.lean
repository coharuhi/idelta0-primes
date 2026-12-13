import BoundedPrimes.IndexedRun

/-! Encode a walk with four flip symbols, four shear symbols and eight idle symbols. The parity a numbers the interleaved polynomial lanes. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

open Classical in
noncomputable def pathOperand (a o x : V) : V :=
  if o < 4 ∧ a = lane o then distance o else
  if 4 ≤ o ∧ o < 8 ∧ a = across (o-4) then distance (o-4)*(2*x) else 0

lemma distance_cases (o : V) : distance o = 1 ∨ distance o = 2 := by
  rcases mod_two (o/2) with h|h
  · exact .inl (by rw [distance,h,add_zero])
  · exact .inr (by rw [distance,h,one_add_one_eq_two])

lemma path_operand (a o : V) : Operand (pathOperand a o) := by
  unfold pathOperand
  by_cases f : o < 4 ∧ a = lane o
  · exact .inl ⟨_,(distance_range o).2,fun x => ite_eq_left f⟩
  by_cases g : 4 ≤ o ∧ o < 8 ∧ a = across (o-4)
  · rcases distance_cases (o-4) with e|e
    · exact .inr (.inl (fun x => by dsimp only; rw [ite_eq_right f,ite_eq_left g,e,one_mul]))
    · exact .inr (.inr (fun x => by dsimp only; rw [ite_eq_right f,ite_eq_left g,e]))
  exact .inl ⟨0,Arithmetic.zero_le _,fun x => by dsimp only; rw [ite_eq_right f,ite_eq_right g]⟩

theorem path_operand_defined (a : V) : DefinableBoundedFunction₂ (pathOperand a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let A := fun o => o < 4 ∧ a = lane o
  let B := fun o => 4 ≤ o ∧ o < 8 ∧ a = across (o-4)
  have g : 𝚺ᴬ₀.DefinableRel₃ (fun y o x =>
      (A o ∧ y = distance o) ∨ (¬ A o ∧ ((B o ∧ y = distance (o-4)*(2*x)) ∨ (¬B o ∧ y = 0)))) := by
    unfold A B distance across lane
    definability
  have b : DefinableBoundedFunction₂ (fun (_ x : V) => 2*(2*(x+1))) := by definability
  obtain ⟨C,hC⟩ := b.1
  refine ⟨⟨C,fun v => le_trans ?_ (hC v)⟩,g.of_iff ?_⟩
  · exact ((path_operand a (v 0)).bound (lt_add_one (v 1))).le
  · intro v
    dsimp only [pathOperand,A,B]
    split <;> first | (split <;> grind only) | grind only

instance path_operand_bounded (a : V) : Bounded₂ (pathOperand a) := (path_operand_defined a).1
instance path_operand_formula (a : V) : 𝚺ᴬ₀.DefinableFunction₂ (pathOperand a) :=
  (path_operand_defined a).2

noncomputable def pathSide (a z i x : V) := pathOperand a (slot 4 16 z i) x

theorem path_plan (z : V) : MovePlan (pathSide 0 z) (pathSide 1 z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact ⟨by unfold pathSide; definability,by unfold pathSide; definability,
    fun i => path_operand _ _,fun i => path_operand _ _⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
