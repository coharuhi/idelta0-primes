import BoundedPrimes.LabelMean

/-! Clear the scale of the intersection trees, using only one comparison at the root of their sum. -/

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

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

lemma label_budget (pw : 0 < w) (pr : 0 < ρ) (hr : n*K ≤ ρ)
    (rate : K*E ≤ (82+16*L)*(M*b)^2*w)
    (raw : 8*w*M^2*(ρ*z) ≤ ρ*σ*m*w*(8*x*y) +
      (ρ*σ*m*E+n*(8*w*M^2*(b*b*m*σ)+0))) :
    K*(M*b)^2*z ≤ σ*(b*b*m)*(K*x*y+(12+2*L)*(M*b)^2) := by
  have pos : 0 < (8 : V) := pos_iff_one_le.mpr
    (le_self_add.trans_eq (show (1 : V)+7 = 8 by grind))
  have a : K*b^2*(8*w*M^2*(ρ*z)) ≤
      K*b^2*(ρ*σ*m*w*(8*x*y)+(ρ*σ*m*E+n*(8*w*M^2*(b*b*m*σ)+0))) :=
    Arithmetic.mul_le_mul_left raw
  have d : ρ*σ*(b*b*m)*(K*E) ≤ ρ*σ*(b*b*m)*((82+16*L)*(M*b)^2*w) :=
    Arithmetic.mul_le_mul_left rate
  have t : 8*w*(M*b)^2*(b*b*m)*σ*(n*K) ≤ 8*w*(M*b)^2*(b*b*m)*σ*ρ :=
    Arithmetic.mul_le_mul_left hr
  have e := Arithmetic.zero_le (6*w*ρ*σ*(b*b*m)*(M*b)^2)
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos pos pw) pr)).mp
  apply le_of_balance (add_le_add (add_le_add (add_le_add a d) t) e)
  grind only

theorem label_mixing (hn : Exponential n N) (lb : Brief b) (lm : Brief m)
    (pair : UniformPair b m α β) (d₁ : 𝚺ᴬ₀.DefinableRel C₁) (d₂ : 𝚺ᴬ₀.DefinableRel C₂)
    (trees : FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) n N (b*b*m) σ ρ G)
    (pf : ∀ y < N, f y = tally b (fun i => C₁ i y))
    (pg : ∀ y < N, g y = tally b (fun i => C₂ i y))
    (pw : 0 < w) (pr : 0 < ρ) (hr : n*K ≤ ρ)
    (rate : K*E ≤ (82+16*L)*(M*b)^2*w)
    (mix : MeanLE n N w E (fun y => 8*(M*f y)*(M*g y)) (fun _ => 8*x*z)) :
    K*(M*b)^2*total (b*b*m) (fun i => G i n 0) ≤
      σ*(b*b*m)*(K*x*z+(12+2*L)*(M*b)^2) := by
  have tree := label_tree lb lm pair d₁ d₂ trees pf pg w M
  exact label_budget pw pr hr rate
    ((mix.rescale (ρ*σ*m)).bound hn tree (constant_tree _ _ _))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
