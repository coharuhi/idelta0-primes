import BoundedPrimes.Projection

/-! Substitution of label prefixes and extension of a checked projection by one block. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem stage_range (ht : t ≤ J) (x z : V) :
    stageVertex W N u s t z x < stageSize N u t :=
  mod_lt _ (R.stages.size ht).range_pos

theorem visible (ht : t ≤ J) (g : Projection F W N u s D t α x y) :
    y < stageSize N u t := by
  obtain ⟨z,_,_,rfl⟩ := g
  exact R.stage_range ht _ z

lemma stage_agree (ht : t ≤ J) (hx : x < N) (eq : Earlier s t z z') :
    stageVertex W N u s t z x = stageVertex W N u s t z' x := by
  unfold stageVertex
  rw [R.trace.earlier hx ht eq]

lemma accepted_agree (ht : t ≤ J) (hx : x < N) (eq : Earlier s t z z')
    (g : Accepted F W N u s t α x z) : Accepted F W N u s t α x z' := by
  intro i hi
  rw [← R.stage_agree (hi.le.trans ht) hx (eq.shorten hi.le)]
  exact eq.copy hi (g i hi)

theorem extend (ht : t < J) (hx : x < N) (g : Projection F W N u s D t α x y) :
    ∃ z < D, Accepted F W N u s (t+1) α x z ∧ y = stageVertex W N u s t z x := by
  obtain ⟨z,_,run,rfl⟩ := g
  obtain ⟨v,hv,eq,rev⟩ := append_reverse R.space ht z
    (stageWord F N u s t α (stageVertex W N u s t z x))
  have id := R.stage_agree ht.le hx eq
  refine ⟨v,hv,?_,id⟩
  intro i hi
  rcases eq_or_lt_of_le (lt_succ_iff_le.mp hi) with e|l'
  · subst i
    rw [← id]
    exact rev
  · exact R.accepted_agree ht.le hx eq run i l'

theorem label_space : Exponential ((4*s+4*s)*J) (D*D) := by
  rw [add_mul,mul_assoc]
  exact R.space.add_mul R.space

theorem label_extend (ht : t < J) (α : V) (ha : a < b*b) :
    ∃ β < D*D, stageLabel s b β t = a ∧ ∀ i < t, stageLabel s b β i = stageLabel s b α i :=
  slot_replace (R.length.add_mul R.length) R.label_space ht ha α

theorem identity (hx : x < N) (α y : V) : Projection F W N u s D 0 α x y ↔ y = x := by
  have e (z : V) : stageVertex W N u s 0 z x = x := by
    rw [stageVertex,initial_size,mul_zero,R.trace.zero _ _ hx,mod_eq_self_of_lt hx]
  constructor
  · rintro ⟨z,_,_,rfl⟩
    exact e z
  · rintro rfl
    exact ⟨0,R.space.range_pos,fun i hi => ((Arithmetic.zero_le i).not_gt hi).elim,(e 0).symm⟩

end Projector

lemma label_agree (F : WordField b) (W : V → V → V → V) (N u D x y : V)
    (eq : ∀ i < t, stageLabel s b β i = stageLabel s b α i) :
    Projection F W N u s D t β x y ↔ Projection F W N u s D t α x y := by
  unfold Projection Accepted stageWord
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [eq i hi]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
