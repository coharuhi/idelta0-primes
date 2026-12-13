import BoundedPrimes.ReduceLetter

/-! Cubes shrink by dropping 2u high bits at every stage. Their sizes and the small-cube powers are available uniformly. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

noncomputable def stageSize (N u t : V) := dropBits N (2*(u*t))

structure CubeStages (N l u J : V) : Prop where
  power : Exponential (2*l) N
  room : 2+u*J ≤ l

namespace CubeStages

variable (H : CubeStages N l u J)
include H

lemma cut (ht : t ≤ J) : u*t ≤ l :=
  (Arithmetic.mul_le_mul_left ht).trans (le_add_self.trans H.room)

lemma length (ht : t ≤ J) : 2 ≤ l-u*t := by
  have bound : 2+u*t ≤ l := (add_le_add_right (Arithmetic.mul_le_mul_left ht) _).trans H.room
  exact le_of_add_le_add_right (bound.trans_eq (sub_add_self_of_le (H.cut ht)).symm)

theorem size (ht : t ≤ J) : Exponential (2*(l-u*t)) (stageSize N u t) := by
  have fit := H.cut ht
  obtain ⟨x,⟨_,hx⟩,_⟩ := power_initial_segment H.power (Arithmetic.mul_le_mul_left fit)
  obtain ⟨y,⟨_,hy⟩,_⟩ := power_initial_segment H.power
    (Arithmetic.mul_le_mul_left (sub_le_self l (u*t)))
  have e := hx.add_mul hy
  rw [← mul_add,add_comm (u*t),sub_add_self_of_le fit] at e
  unfold stageSize
  rw [drop_eq hx,← e.uniq H.power,div_mul_right _ hx.range_pos]
  exact hy

lemma nested (ht : t < J) : l-u*(t+1) ≤ l-u*t := by
  have a := H.cut ht.le
  have b := H.cut (succ_le_iff_lt.mpr ht)
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le a,add_assoc,add_comm u]
    have eq := sub_add_self_of_le b
    simpa only [mul_add,mul_one] using eq
  exact le_self_add.trans_eq e

theorem ratio (ht : t < J) (hq : Exponential (2*u) q) :
    stageSize N u t = stageSize N u (t+1)*q := by
  have next := (H.size (succ_le_iff_lt.mpr ht)).add_mul hq
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le (H.cut ht.le),add_assoc,add_comm u]
    have eq := sub_add_self_of_le (H.cut (succ_le_iff_lt.mpr ht))
    simpa only [mul_add,mul_one] using eq
  rw [← mul_add,e] at next
  exact (H.size ht.le).uniq next

end CubeStages

lemma initial_size (N u : V) : stageSize N u 0 = N := by
  have h : Exponential (2*(u*0)) 1 := by rw [mul_zero,mul_zero]; exact Exponential.exponential_zero_one
  rw [stageSize,drop_eq h,div_one]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
