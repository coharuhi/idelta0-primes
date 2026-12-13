import BoundedPrimes.ShiftedScore
import BoundedPrimes.Advantage

/-! A predictor advantage forces a strict separation between the overall mean and each failing row. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p P m a b c D W u v z : V} {A B : V → Prop} {w : V → V}

lemma sum_shift {f g : V → V} (l : Brief m) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (dw : DefinableBoundedFunction₁ w)
    (e : ∀ i < m, w i + g i = p + f i) :
    total m w + total m g = m*p + total m f :=
  Sums.unique (((l.tot dw).add (l.tot dg)).congr e) ((sum_constant m p).add (l.tot df))

lemma raise_margin (adv : W*v + m < W*u) (e : z+v = m+u) :
    4*W*m+2*m ≤ 4*W*z := by
  apply (add_le_add_iff_right (4*W*v)).mp
  calc
    _ = 4*W*m+(4*(W*v)+2*m) := by grind
    _ ≤ 4*W*m+(4*(W*v)+4*m) := add_le_add_right
      (add_le_add_right (Arithmetic.mul_le_mul_right (show (2 : V) ≤ 4 by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 4))) _) _
    _ = 4*W*m+4*(W*v+m) := by grind
    _ ≤ 4*W*m+4*(W*u) := add_le_add_right (Arithmetic.mul_le_mul_left adv.le) _
    _ = 4*W*(m+u) := by grind
    _ = _ := by rw [← e,mul_add]

theorem global_score (l : Brief p) (r : Brief P)
    (dA : 𝚺ᴬ₀.DefinablePred A) (dB : 𝚺ᴬ₀.DefinablePred B)
    (dw : DefinableBoundedFunction₁ w) (s : Shifted p P A B w)
    (ha : CountOf (P*p) A a) (hb : CountOf (P*p) B b)
    (adv : W*b + P*p < W*a) :
    4*W*(P*p)+2*(P*p) ≤ 4*W*total P w := by
  have e := sum_shift r (votes_defined l P dA) (votes_defined l P dB) dw (fun i _ => s i)
  rw [flatten_votes l r dA ha,flatten_votes l r dB hb] at e
  exact raise_margin adv e

lemma score_deficit (e : z+v = m*p+u) (low : D*u ≤ D*v+p*m)
    (high : D*(P*p)+2*(P*p) ≤ D*a) : D*(P*z)+m*(P*p) ≤ D*(m*a) := by
  have bound : D*z ≤ D*(m*p)+p*m := by
    apply (add_le_add_iff_right (D*v)).mp
    calc
      _ = D*(z+v) := (mul_add _ _ _).symm
      _ = D*(m*p)+D*u := by rw [e,mul_add]
      _ ≤ D*(m*p)+(D*v+p*m) := add_le_add_right low _
      _ = _ := by ac_rfl
  calc
    _ = P*(D*z)+m*(P*p) := by ac_rfl
    _ ≤ P*(D*(m*p)+p*m)+m*(P*p) := add_le_add_left (Arithmetic.mul_le_mul_left bound) _
    _ = m*(D*(P*p)+2*(P*p)) := by grind
    _ ≤ m*(D*a) := Arithmetic.mul_le_mul_left high
    _ = _ := by ac_rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes
