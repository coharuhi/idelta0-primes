import BoundedPrimes.ColumnSum

/-! Multiplying by Z rotates the vector at t. The column that wraps around acquires a factor t. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma shifted_bit (hi : i < w*(h+1)) (x : V) :
    digit (i+1) (2*x) = digit i x := by
  rw [digit_succ (hi.trans_eq R.hk.log_eq_of_exp.symm),div_mul_right _ zero_lt_two]

lemma shift_top (hx : 2*x < K) :
    digit ((w-1)+w*h) x = 0 := by
  have e : (w-1)+w*h+1 = w*(h+1) := by
    rw [add_right_comm, sub_add_self_of_le (pos_iff_one_le.mp R.width),mul_add,mul_one,add_comm]
  have lt := (lt_add_one ((w-1)+w*h)).trans_eq e
  rw [← R.shifted_bit lt,e,digit_eq R.hk,div_eq_zero_of_lt _ hx,zero_mod]

theorem point_shift (hi : i+1 < w) (ax : AtColumn F w K h x i t a) :
    AtColumn F w K h (2*x) (i+1) t a := by
  obtain ⟨u,hu,cu,eu⟩ := ax
  refine ⟨u,hu,?_,eu⟩
  intro j hj
  rw [cu j hj,add_right_comm i 1,R.shifted_bit (capacity ((lt_add_one i).trans hi) j)]

theorem point_wrap (ht : t < p) (hx : 2*x < K) (ax : AtColumn F w K h x (w-1) t a) :
    AtColumn F w K h (2*x) 0 t (F.mul t a) := by
  obtain ⟨u,_,cu,eu⟩ := ax
  obtain ⟨v,⟨hv,cv⟩,_⟩ := R.column R.gt (2*x) 0
  refine ⟨v,hv,cv,R.eval_shift F ht eu ?_ ?_ ?_⟩
  · rw [cu 0 (lt_succ_iff_le.mpr (Arithmetic.zero_le h)),sub_zero,R.shift_top hx]
  · intro j hj
    have eq : h-(j+1)+1 = h-j := by
      apply add_right_cancel (b := j)
      rw [add_assoc,add_comm 1 j,sub_add_self_of_le (succ_le_iff_lt.mpr hj),sub_add_self_of_le hj.le]
    have cut : (w-1)+w*(h-(j+1))+1 = w*(h-j) := by
      rw [add_right_comm,sub_add_self_of_le (pos_iff_one_le.mp R.width),← eq,mul_add,mul_one,add_comm]
    have top : w-1 < w := by
      exact (lt_add_one _).trans_eq (sub_add_self_of_le (pos_iff_one_le.mp R.width))
    rw [cv j (lt_succ_iff_le.mpr hj.le),cu (j+1) (add_lt_add_left hj _),zero_add,← cut,
      R.shifted_bit (capacity top _)]
  · rw [cv h (lt_add_one _),Arithmetic.sub_self,mul_zero,zero_add,digit_low,mod_mul_self_right]

end ColumnSpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
