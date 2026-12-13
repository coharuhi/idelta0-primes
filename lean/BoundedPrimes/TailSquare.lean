import BoundedPrimes.ShortMass

/-! Chebyshev's inequality with cleared denominators and no signed sums. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


lemma gap_square (le : a+c ≤ b) : c*c + 2*b*a ≤ a*a + b*b := by
  have eq := sub_add_self_of_le (le_self_add.trans le : a ≤ b)
  have hc : c ≤ b-a := (add_le_add_iff_right a).mp (by rwa [eq,add_comm c])
  have e : (b-a)*(b-a) + 2*b*a = a*a + b*b := by
    generalize h : b-a = t at *
    rw [← eq]
    grind
  exact (add_le_add_left (times_le hc hc) _).trans_eq e

variable {D : V}

lemma flag_square (P : Prop) (h : P → D*a+c ≤ D*b) :
    c*c*truthBit P + (D*D*(2*b))*a ≤ D*D*(a*a)+D*D*(b*b) := by
  by_cases e : P
  · simp only [truthBit,e,ite_true,mul_one]
    exact le_trans (le_of_eq (show _ = c*c+2*(D*b)*(D*a) by grind))
      ((gap_square (h e)).trans_eq (by grind))
  · simp only [truthBit,e,ite_false,mul_zero,zero_add]
    exact le_trans (le_of_eq (show _ = 2*(D*a)*(D*b) by grind))
      ((two_mul_le_add_sq (D*a) (D*b)).trans_eq (by grind))

theorem brief_chebyshev {P : V → Prop} (count : CountOf m P v) (s : Sums m f (m*b))
    (sqsum : Sums m (fun i => f i*f i) u) (moment : u ≤ m*(b*b)+k)
    (low : ∀ i < m, P i → D*f i+c ≤ D*b) : c*c*v ≤ D*D*k := by
  have h := Sums.mono ((Sums.scale count (c*c)).add (s.scale (D*D*(2*b))))
    ((sqsum.scale (D*D)).add (sum_constant m (D*D*(b*b))))
    (fun i hi => flag_square (P i) (low i hi))
  have g := h.trans (add_le_add_left (Arithmetic.mul_le_mul_left moment) _)
  apply (add_le_add_iff_right (D*D*(2*b)*(m*b))).mp
  exact g.trans_eq (by grind)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
