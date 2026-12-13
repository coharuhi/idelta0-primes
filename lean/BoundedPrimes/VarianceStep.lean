import BoundedPrimes.LazyRate

/-! Use the positive part of the difference of two estimated roots as a single nonnegative variance numerator. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma positive_step {p q r s : V} (h : 512*p+510*s ≤ 512*q+510*r+E) :
    512*(p-q) ≤ 510*(r-s)+E := by
  rcases le_total p q with l | l
  · rw [sub_eq_zero_iff_le.mpr l,mul_zero]
    exact Arithmetic.zero_le _
  have top : r ≤ r-s+s := by
    rcases le_total r s with k | k
    · exact k.trans le_add_self
    · exact (sub_add_self_of_le k).ge
  have t := h.trans (add_le_add_left (add_le_add_right
    (Arithmetic.mul_le_mul_left top) (512*q)) E)
  apply (add_le_add_iff_right (512*q+510*s)).mp
  calc
    _ = 512*(p-q+q)+510*s := by grind only
    _ = 512*p+510*s := by rw [sub_add_self_of_le l]
    _ ≤ _ := t
    _ = _ := by grind only

noncomputable def varianceLoss (n F err : V) :=
  err+n*((512*F+510*F)+(512*F+510*F))

theorem variance_step (hn : Exponential n N)
    (d : MeanLE n N w E
      (fun y => 512*p y+510*k y) (fun y => 512*q y+510*h y))
    (p₁ : MeanTree n N F (fun y => w*p y) P) (q₁ : MeanTree n N F (fun y => w*q y) Q)
    (p₀ : MeanTree n N F (fun y => w*h y) T) (q₀ : MeanTree n N F (fun y => w*k y) U) :
    512*(P n 0-Q n 0) ≤ 510*(T n 0-U n 0)+varianceLoss n F E := by
  have left := (p₁.scale 512).add (q₀.scale 510)
  have right := (q₁.scale 512).add (p₀.scale 510)
  have e := d.bound hn
    ⟨left.graph,fun y hy => (left.leaf y hy).trans (by grind only),left.upper,left.lower⟩
    ⟨right.graph,fun y hy => (right.leaf y hy).trans (by grind only),right.upper,right.lower⟩
  exact positive_step e

end FFL.FirstOrder.Arithmetic.BoundedPrimes
