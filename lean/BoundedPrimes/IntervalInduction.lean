import BoundedPrimes.IntervalChild

/-! Bounded induction over the remaining number of projections. The error grows additively, even for nonstandard depths. -/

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

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

theorem advance (ht : t < J) (ih : IntervalStatement G N l u J D p M B E (t+1)) :
    IntervalStatement G N l u J D p M B E t := by
  intro α hα a _ w _ hp hw
  have st := R.data.proj.stages
  obtain ⟨k,ek,pk,fit⟩ := R.partition ht hw
  have lq := R.data.labels.mono R.data.small.le
  have rows := R.book.parts st ht.le hα hp k q
  have left := (R.book.read st ht.le hα hp).1
  have d := R.data.proj.parts_defined R.inject t α a w k
  have root := short_union_root (st.size ht.le) lq R.data.pos (R.data.local_precision t)
    R.data.budget.pk R.data.unit R.fee d left rows (fun _ _ => interval_cover pk fit)
  have run := lq.tot (family_column rows.1 (cubeBits l u t) 0)
  rw [st.ratio ht R.data.blocks]
  apply add_child_prices ht fit run root
  intro i _
  exact R.child ht ih hα (part_fit hp k i) ((Arithmetic.mul_le_mul_left (part_small w k i)).trans_eq ek)

theorem interval_induction (ht : t ≤ J) :
    IntervalStatement G N l u J D p M B E t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := interval_statement_defined R.book.1 N l u J D p M B E
  have all : ∀ i ≤ J, IntervalStatement G N l u J D p M B E (J-i) := by
    intro i
    induction i using ISigma0.succ_induction
    · definability
    case zero =>
      intro _
      rw [sub_zero]
      exact R.base
    case succ i ih =>
      intro top
      have hi := succ_le_iff_lt.mp top
      obtain ⟨lt,_,eq⟩ := reverse_index hi
      apply R.advance lt
      rw [← eq]
      exact ih hi.le
  have eq : J-(J-t) = t := by
    apply add_right_cancel (b := J-t)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,sub_add_self_of_le ht]
  exact eq ▸ all (J-t) (sub_le_self _ _)

end IntervalFrame

end FFL.FirstOrder.Arithmetic.BoundedPrimes
