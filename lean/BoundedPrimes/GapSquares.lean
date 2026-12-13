import BoundedPrimes.MeanLE

/-! Pointwise inequalities for the combined shear and boundary proof. No division in the model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

noncomputable def posDot (x c u v : V) := x*u+c*v
noncomputable def negDot (x c u v : V) := x*v+c*u
noncomputable def payP (x c u v : V) := 8*posDot x c u v + negNorm u v
noncomputable def payN (x c u v : V) := 8*negDot x c u v + posNorm u v

lemma square_transfer {l h : V} (u v : V) (eq : l+posNorm u v = h+negNorm u v) : l ≤ h := by
  apply (add_le_add_iff_right (negNorm u v)).mp
  exact (add_le_add_right (two_mul_le_add_sq u v) _).trans_eq eq

lemma shear_square (x c t u v : V) :
    payP t c u v + (8*negDot x c u v + 16*negNorm x t) ≤
    payN t c u v + (8*posDot x c u v + 16*posNorm x t) := by
  apply square_transfer (4*x+u) (4*t+v)
  unfold payP payN posDot negDot posNorm negNorm
  grind

lemma flip_square (x c t u v : V) :
    16*posDot x c u v + 8*negNorm u v + 2*negNorm x t +
      (8*negDot x c u v + 8*posDot t c v u) ≤
    16*negDot x c u v + 8*posNorm u v + 2*posNorm x t +
      (8*posDot x c u v + 8*negDot t c v u) := by
  have sq := two_mul_le_add_sq (x+2*v) (t+2*u)
  apply (add_le_add_iff_right (2*(2*(x+2*v)*(t+2*u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold posDot negDot posNorm negNorm
  grind

lemma full_square (x c u v : V) :
    8*posDot x c u v + 4*negNorm x c + 4*negNorm u v ≤
    8*negDot x c u v + 4*posNorm x c + 4*posNorm u v := by
  have sq := two_mul_le_add_sq (x+v) (c+u)
  apply (add_le_add_iff_right (4*(2*(x+v)*(c+u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold posDot negDot posNorm negNorm
  grind

end FFL.FirstOrder.Arithmetic.BoundedPrimes
