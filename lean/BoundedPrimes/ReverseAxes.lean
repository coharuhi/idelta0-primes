import BoundedPrimes.OperandBits

/-! Translate the reveal order in the spectral proof into coefficient numbers in the two polynomials. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

lemma dual_bit (hb : b < 2) : 1-(1-b) = b := by
  rcases binary_choice hb with e|e <;> simp [e]

lemma reverse_axis (hb : b < 2) (hu : u < l) (e : u+1+i = l) :
    axis (2*l) b u = (1-b)+2*i := by
  have small := lt_succ_iff_le.mp (hb.trans_eq one_add_one_eq_two.symm)
  apply add_right_cancel (b := b+2*u+1)
  rw [axis_rank hb hu]
  calc
    _ = 2*(u+1+i) := by rw [e]
    _ = (1-b+b)+2*i+2*u+1 := by rw [sub_add_self_of_le small]; grind only
    _ = _ := by ac_rfl

lemma axis_coordinates (ha : a < 2) (hb : b < 2) (hu : u < l)
    (e : a+2*i = axis (2*l) b u) : a = 1-b ∧ u+1+i = l := by
  have r := sub_add_self_of_le (succ_le_iff_lt.mpr hu)
  have rev : u+1+(l-(u+1)) = l := (add_comm _ _).trans r
  rw [reverse_axis hb hu rev] at e
  have lt : 1-b < 2 := (sub_le_self _ _).trans_lt one_lt_two
  have eq := congrArg (·%2) e
  have eq' := congrArg (·/2) e
  rw [low_pack ha,low_pack lt] at eq
  rw [high_pack ha,high_pack lt] at eq'
  exact ⟨eq,by rw [eq',rev]⟩

lemma reverse_control (ha : a < 2) (hi : i < l) (hb : b < 2) (hc : c < 2) (d y : V) :
    ShiftControl l b c d (a+2*i) y ↔
    a = 1-b ∧ ∃ j < l, i = j+d ∧ digit ((1-c)+2*j) y = 1 := by
  constructor
  · rintro ⟨u,hu,e,top,hit⟩
    obtain ⟨ab,rev⟩ := axis_coordinates ha hb hu e
    have r := sub_add_self_of_le (succ_le_iff_lt.mpr top)
    have rev' : u+d+1+(l-(u+d+1)) = l := (add_comm _ _).trans r
    rw [reverse_axis hc top rev'] at hit
    have eq : i = l-(u+d+1)+d := by
      apply add_left_cancel (a := u+1)
      exact rev.trans (rev'.symm.trans (by ac_rfl))
    exact ⟨ab,_,(le_self_add.trans_eq eq.symm).trans_lt hi,eq,hit⟩
  · rintro ⟨rfl,j,_,rfl,hit⟩
    let u := l-(j+d+1)
    have rev : u+1+(j+d) = l := by
      rw [add_assoc,add_comm 1,sub_add_self_of_le (succ_le_iff_lt.mpr hi)]
    have rev' : u+d+1+j = l := (show u+d+1+j = u+1+(j+d) by ac_rfl).trans rev
    have top := succ_le_iff_lt.mp (le_self_add.trans_eq rev')
    have hu := (le_self_add.trans_lt top : u < l)
    refine ⟨u,hu,(reverse_axis hb hu rev).symm,top,?_⟩
    rw [reverse_axis hc top rev']
    exact hit

end FFL.FirstOrder.Arithmetic.BoundedPrimes
