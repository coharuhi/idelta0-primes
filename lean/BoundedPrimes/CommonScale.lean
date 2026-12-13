import BoundedPrimes.ScaleTransfer

/-! Move the averaged intersection bound to prescribed input and intersection trees, losing ten units of 1/K. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

lemma rate_product (pos : 0 < K) (ar : r ≤ D) (as' : s ≤ D)
    (hr : K*D*x ≤ B*(K*r+2*D)) (hs : K*D*y ≤ B*(K*s+2*D)) :
    K*D^2*x*y ≤ B^2*(K*r*s+8*D^2) := by
  have e : (K*r+2*D)*(K*s+2*D) ≤ K*(K*r*s+8*D^2) := by
    have u : K*r*(2*D) ≤ K*D*(2*D) := times_le (Arithmetic.mul_le_mul_left ar) le_rfl
    have v : K*s*(2*D) ≤ K*D*(2*D) := times_le (Arithmetic.mul_le_mul_left as') le_rfl
    have z : 4*D^2 ≤ K*(4*D^2) := le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp pos)
    exact le_of_balance (add_le_add (add_le_add u v) z) (by grind only)
  have m := times_le hr hs
  rw [mul_mul_mul_comm B,← sq] at m
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance (m.trans (Arithmetic.mul_le_mul_left e)) (by grind only)

lemma rate_change (pB : 0 < B) (pσ : 0 < σ)
    (prod : K*D^2*x*y ≤ B^2*(K*r*s+8*D^2))
    (agg : K*σ*u ≤ K*D*v+2*c*D*σ)
    (mix : K*B^2*v ≤ σ*c*(K*x*y+H*B^2)) :
    K*D*u ≤ c*(K*r*s+(H+10)*D^2) := by
  have e : σ*c*(K*D^2*x*y) ≤ σ*c*(B^2*(K*r*s+8*D^2)) :=
    Arithmetic.mul_le_mul_left prod
  have g : D^2*(K*B^2*v) ≤ D^2*(σ*c*(K*x*y+H*B^2)) := Arithmetic.mul_le_mul_left mix
  have h : D*B^2*(K*σ*u) ≤ D*B^2*(K*D*v+2*c*D*σ) := Arithmetic.mul_le_mul_left agg
  apply (mul_le_mul_iff_right₀ (mul_pos pσ (pow_pos pB 2))).mp
  exact le_of_balance (add_le_add (add_le_add h g) e) (by grind only)

theorem common_intersection (hn : Exponential n N) (lc : Brief c)
    (pB : 0 < B) (pσ : 0 < σ) (pw : 0 < W) (pr : 0 < ρ) (pk : 0 < K)
    (base : n*K*E ≤ B) (lo : n*K ≤ W) (hi : n*K ≤ ρ)
    (dx : 𝚺ᴬ₀.DefinableRel X) (dy : 𝚺ᴬ₀.DefinableRel Y)
    (inc : ∀ i < c, ∀ x < N, X i x → Y i x)
    (left : Estimates A n N D W P) (right : Estimates C n N D W Q)
    (images : FamilyTree X n N c D W G)
    {R S : V → V → V}
    (l₀ : MeanTree n N E (fun y => B*truthBit (A y)) R)
    (r₀ : MeanTree n N E (fun y => B*truthBit (C y)) S)
    (g₀ : FamilyTree Y n N c σ ρ G')
    (mix : K*B^2*total c (fun i => G' i n 0) ≤
      σ*c*(K*R n 0*S n 0+H*B^2)) :
    K*D*total c (fun i => G i n 0) ≤ c*(K*P n 0*Q n 0+(H+10)*D^2) := by
  have a := l₀.to_estimate hn left base lo pw (fun _ _ => id)
  have b := r₀.to_estimate hn right base lo pw (fun _ _ => id)
  have u := rate_product pk (left.range _ le_rfl _ hn.range_pos)
    (right.range _ le_rfl _ hn.range_pos) a b
  exact rate_change pB pσ u (images.transfer hn lc g₀ dx dy lo hi pw pr inc) mix

end FFL.FirstOrder.Arithmetic.BoundedPrimes
