import BoundedPrimes.ColumnSimulation

/-! At one evaluation point, adding binary polynomials by XOR adds their column values. -/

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

lemma bit_sum (F : WordField p) (hx : x < K) (hi : i < w*(h+1)) (y : V) :
    digit i (fieldAdd K x y) = fieldAdd p (digit i x) (digit i y) := by
  have eq := (field_add_spec R.hk hx y).2 i hi
  have small := digit_le_one i (fieldAdd K x y)
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a|a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b|b <;>
    rw [a,b] at eq ⊢
  · rw [F.add_zero F.pow.pos]
    exact (le_one_iff_eq_zero_or_one.mp small).resolve_right (fun e => eq.mp e rfl)
  · rw [F.zero_add R.gt]
    exact eq.mpr zero_ne_one
  · rw [F.add_zero R.gt]
    exact eq.mpr one_ne_zero
  · rw [F.add_self R.gt]
    exact (le_one_iff_eq_zero_or_one.mp small).resolve_right (fun e => eq.mp e rfl)

omit R in
lemma capacity (hi : i < w) (j : V) : i+w*(h-j) < w*(h+1) := by
  rw [mul_add,mul_one,add_comm i]
  exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_left (sub_le_self h j)) hi

theorem point_sum (ht : t < p) (hx : x < K) (hi : i < w)
    (ax : AtColumn F w K h x i t a) (by' : AtColumn F w K h y i t b) :
    AtColumn F w K h (fieldAdd K x y) i t (fieldAdd p a b) := by
  obtain ⟨u,_,cu,eu⟩ := ax
  obtain ⟨v,_,cv,ev⟩ := by'
  obtain ⟨z,⟨hz,cz⟩,_⟩ := R.column R.gt (fieldAdd K x y) i
  refine ⟨z,hz,cz,R.eval_add F ht eu ev ?_⟩
  intro j hj
  rw [cz j hj,cu j hj,cv j hj,R.bit_sum F hx (capacity hi j)]

end ColumnSpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
