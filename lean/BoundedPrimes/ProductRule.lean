import BoundedPrimes.Certificates
import BoundedPrimes.FieldXor

/-! A record names the interval size, two arguments and one result. In a
quadratic extension the five products below live at half the bit width. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

noncomputable def claimWord (p x y z : V) := ⟪⟪p,x⟫,⟪y,z⟫⟫

noncomputable def recombine (q a b c d e : V) :=
  fieldAdd q a e + q * fieldAdd q (fieldAdd q b c) d

def Subproducts (P : V → Prop) (q x y z : V) : Prop :=
  ∃ a < q, ∃ b < q, ∃ c < q, ∃ d < q, ∃ e < q,
    P (claimWord q (x%q) (y%q) a) ∧ P (claimWord q (x%q) (y/q) b) ∧
    P (claimWord q (x/q) (y%q) c) ∧ P (claimWord q (x/q) (y/q) d) ∧
    P (claimWord q (q/2) d e) ∧ z = recombine q a b c d e

def ProductStep (P : V → Prop) (p x y z : V) : Prop :=
  (p = 2 ∧ z = x*y) ∨ ∃ q ≤ p, 1 < q ∧ q*q = p ∧ Subproducts P q x y z

def productRule : Inference V := fun P r =>
  ProductStep P (π₁ (π₁ r)) (π₂ (π₁ r)) (π₁ (π₂ r)) (π₂ (π₂ r))

theorem rule_at (P : V → Prop) (p x y z : V) :
    productRule P (claimWord p x y z) ↔ ProductStep P p x y z := by
  simp [productRule, claimWord]

theorem product_positive : PositiveRule (productRule (V := V)) := by
  intro P Q le r h
  unfold productRule ProductStep at *
  rcases h with base | ⟨q, l, pos, sq, a, ha, b, hb, c, hc, d, hd, e, he, u, v, w, s, t, z⟩
  · exact Or.inl base
  · exact Or.inr ⟨q, l, pos, sq, a, ha, b, hb, c, hc, d, hd, e, he,
      le _ u, le _ v, le _ w, le _ s, le _ t, z⟩

lemma pair_fits {B x y : V} (hx : x < B) (hy : y < B) : ⟪x,y⟫ < B^2 := by
  rw [sq]
  rcases lt_or_ge x y with h | h
  · rw [show ⟪x,y⟫ = y*y+x by simp [pair, h]]
    exact lt_of_le_of_lt (add_le_add_left (show y*y ≤ B*y from Arithmetic.mul_le_mul_right hy.le) x)
      (by rw [add_comm]; exact pack_lt hx hy)
  · rw [show ⟪x,y⟫ = x*x+x+y by simp [pair, h.not_gt]]
    have bound : x*x+x ≤ B*x := by
      simpa only [add_mul, one_mul] using
        (show (x+1)*x ≤ B*x from Arithmetic.mul_le_mul_right (succ_le_iff_lt.mpr hx))
    exact lt_of_le_of_lt (add_le_add_left bound y) (by rw [add_comm]; exact pack_lt hy hx)

lemma claim_fits {p x y z B : V} (hp : p < B) (hx : x < B) (hy : y < B) (hz : z < B) :
    claimWord p x y z < B^4 := by
  rw [pow_four_eq_sq_sq]
  exact pair_fits (pair_fits hp hx) (pair_fits hy hz)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
