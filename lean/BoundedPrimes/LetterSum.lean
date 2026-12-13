import BoundedPrimes.PathFirst

/-! Evaluate the sixteen-symbol sum exactly, separating four flips, four shears and eight idle choices. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma brief_sixteen : Brief (16 : V) := by simpa using (standard_brief (V := V) 16)

lemma four_congr (h : ∀ i < 4, f i = g i) : fourSum f = fourSum g := by
  unfold fourSum
  rw [h _ (four_code zero_lt_two zero_lt_two),h _ (four_code zero_lt_two one_lt_two),
    h _ (four_code one_lt_two zero_lt_two),h _ (four_code one_lt_two one_lt_two)]

theorem letter_sum (hn : Exponential (2*l) N) (T : V → V → V) (y : V)
    (dg : DefinableBoundedFunction₁ g)
    (h : ∀ a < 16, g a = f (letter hn T a y)) :
    total 16 g = 8*f y + (fourMoved T f y + fourMoved (flipAt hn) f y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  have two : Brief (2 : V) := by simpa using (standard_brief (V := V) 2)
  have four : Brief (4 : V) := by simpa using (standard_brief (V := V) 4)
  have eight : Brief (8 : V) := by simpa using (standard_brief (V := V) 8)
  have e : (4 : V)+4 = 8 := by grind only
  have u : (8 : V)+8 = 16 := by grind only
  have a : (4 : V) ≤ 8 := le_self_add.trans_eq e
  have b : (8 : V) ≤ 16 := le_self_add.trans_eq u
  have d : DefinableBoundedFunction₁ (fun i => g (4+i)) := by definability
  have r : Sums 8 (fun i => g (8+i)) (8*f y) := by
    apply (sum_constant _ _).congr
    intro i hi
    have high : 8 ≤ 8+i := le_self_add
    rw [h _ ((add_lt_add_right hi 8).trans_eq u),letter,ite_eq_right (a.trans high).not_gt,
      ite_eq_right high.not_gt]
  have s := eight.tot dg
  have all := brief_sixteen.tot dg
  have middle := s
  rw [← e] at middle
  have eq := sum_append middle (four.tot dg) (four.tot d)
  rw [e,quad_total two dg,quad_total two d] at eq
  have flips : fourSum g = fourMoved (flipAt hn) f y := by
    apply four_congr
    intro i hi
    rw [h _ (hi.trans_le (a.trans b)),letter,ite_eq_left hi]
    rfl
  have shears : fourSum (fun i => g (4+i)) = fourMoved T f y := by
    apply four_congr
    intro i hi
    have mid := (add_lt_add_right hi 4).trans_eq e
    have low : 4 ≤ 4+i := le_self_add
    rw [h _ (mid.trans_le b),letter,ite_eq_right low.not_gt,ite_eq_left mid,add_sub_self']
    rfl
  rw [← u] at all
  have endpt := sum_append all s r
  rw [u,eq,flips,shears] at endpt
  exact endpt.trans (by ac_rfl)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
