import BoundedPrimes.ProductSquare

/-! The mixed mean costs two square errors, two linear errors and two products with the drift of the means. -/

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

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

lemma mean_product_shift (hx : x ≤ u+δ) (hy : y ≤ v+δ) (hu : u ≤ B) (hb : y ≤ B) :
    8*x*y ≤ 8*u*v + 16*B*δ := by
  have t := times_le (le_refl δ) hb
  have s := times_le hu (le_refl δ)
  calc
    _ = 8*(x*y) := by grind only
    _ ≤ 8*((u+δ)*y) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hx)
    _ = 8*(u*y+δ*y) := by grind only
    _ ≤ 8*(u*(v+δ)+δ*B) :=
      Arithmetic.mul_le_mul_left (add_le_add (Arithmetic.mul_le_mul_left hy) t)
    _ = 8*(u*v+u*δ+δ*B) := by grind only
    _ ≤ 8*(u*v+B*δ+δ*B) :=
      Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_right s _) _)
    _ = _ := by grind only

lemma precision_room (one : 1 ≤ n) (K : V) :
    n*K ≤ n*(n+3)*K ∧ n*(n+3)*K ≤ walkPrecision n K := by
  have e : n+3 ≤ 4*n := by
    have x : 3*1 ≤ 3*n := Arithmetic.mul_le_mul_left one
    exact (show n+3 = n+3*1 by grind only).le.trans
      ((add_le_add_right x n).trans_eq (by grind only))
  have p : n^2 ≤ n^4 := by
    have h : 1 ≤ n^2 := by rw [sq]; exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
    rw [pow_four_eq_sq_sq,sq (n^2)]
    exact le_mul_of_one_le_right (Arithmetic.zero_le _) h
  have t : n*(n+3) ≤ 49680*n^4 := by
    calc
      _ ≤ n*(4*n) := Arithmetic.mul_le_mul_left e
      _ = 4*n^2 := by grind only
      _ ≤ _ := times_le (le_self_add.trans_eq (show (4 : V)+49676 = 49680 by grind)) p
  exact ⟨Arithmetic.mul_le_mul_right
    (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans le_self_add)),
    Arithmetic.mul_le_mul_right t⟩

noncomputable def productLoss (n j B E D W u v : V) :=
  pairFee n (W*D) E (8*B^2*D) B u v + W*D*(16*B*(j*(n*(n+3)*E)))

theorem product_rate (one : 1 ≤ n)
    (hu : K*u ≤ 9*B^2*(W*D)) (hv : K*v ≤ 9*B^2*(W*D))
    (p : walkPrecision n K * E ≤ B) (q : walkPrecision n K ≤ W) (j : V) :
    K*productLoss n j B E D W u v ≤ (82+16*j)*B^2*(W*D) := by
  obtain ⟨a,t⟩ := precision_room one K
  have f : n*K*E ≤ B := (Arithmetic.mul_le_mul_right (a.trans t)).trans p
  have g : n*(n+3)*K*E ≤ B := (Arithmetic.mul_le_mul_right t).trans p
  have m : 32*B^2*D*(n*K) ≤ 32*B^2*D*W :=
    Arithmetic.mul_le_mul_left (a.trans (t.trans q))
  have r : 32*B*(W*D)*(n*K*E) ≤ 32*B*(W*D)*B := Arithmetic.mul_le_mul_left f
  have z : 16*B*(W*D)*j*(n*(n+3)*K*E) ≤ 16*B*(W*D)*j*B := Arithmetic.mul_le_mul_left g
  apply le_of_balance (add_le_add (add_le_add (add_le_add (add_le_add hu hv) m) r) z)
  unfold productLoss pairFee fee
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
