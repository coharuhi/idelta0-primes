import BoundedPrimes.ProjectionDensity

/-! A sufficient integer error budget for the density inequality. The tree denominator is D = Z E and M is the smallest cube size. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {G₀ : V → V → V → V}

structure DensityBudget (K H q M Z : V) : Prop where
  pk : 0 < K
  pm : 0 < M
  pz : 0 < Z
  quadratic : 8*Z*(q*q) ≤ M^2
  linear : 2*Z*densityLoss q H ≤ K

theorem DensityBudget.quadratic_fee (h : DensityBudget K H q M Z) (ht : M*t ≤ 2*D) :
    2*Z*(K*(q*q)*t^2) ≤ K*D^2 := by
  have top := times_le ht ht
  have low : 8*Z*(q*q)*(t*t) ≤ M^2*(t*t) := Arithmetic.mul_le_mul_right h.quadratic
  have mid : M^2*(t*t) = M*t*(M*t) := by grind only
  have e : K*(8*Z*(q*q)*(t*t)) ≤ K*(2*D*(2*D)) :=
    Arithmetic.mul_le_mul_left ((low.trans_eq mid).trans top)
  have pos : (0 : V) < 4 := zero_lt_two.trans_le
    (le_self_add.trans_eq (show (2 : V)+2 = 4 by grind only))
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance e (by grind only)

theorem DensityBudget.simplify (h : DensityBudget K H q M Z) (pd : 0 < D) (de : D = Z*E)
    (ht : M*t ≤ 2*D)
    (raw : K*D*x ≤ K*D*t + K*(q*q)*t^2 + densityLoss q H*D^2) :
    x ≤ t+E := by
  have a := h.quadratic_fee ht
  have b : 2*Z*densityLoss q H*D^2 ≤ K*D^2 := Arithmetic.mul_le_mul_right h.linear
  have bound : K*(q*q)*t^2 + densityLoss q H*D^2 ≤ K*D*E := by
    apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two h.pz)).mp
    apply le_of_balance (add_le_add a b)
    rw [de]
    grind only
  apply (mul_le_mul_iff_right₀ (mul_pos h.pk pd)).mp
  rw [mul_add]
  rw [add_assoc] at raw
  exact raw.trans (add_le_add_right bound _)

theorem density_inequality (hn : Exponential n N) (hk : Exponential k q)
    (lq : Brief q) (lc : Brief c) (pc : 0 < c) (many : 2 ≤ q)
    (mix : PairMix n N K H q c Z₀) (dz : DefinableBoundedFunction₃ Z₀)
    (pD : 0 < D) (pw : 0 < W) (prec : (n+k)*K ≤ W)
    (fam : TestSupply n N (c*(q*q)) D W)
    (dA : 𝚺ᴬ₀.DefinablePred A) (tree : Estimates A (n+k) (N*q) D W P)
    (hr : SuffixOnly (n+k) (N*q) P)
    (bound : ImageBound (fun i y => A (y+N*i)) Z₀ n N D W q c t)
    (budget : DensityBudget K H q M Z) (de : D = Z*E) (ht : M*t ≤ 2*D) :
    q*P (n+k) 0 ≤ t+E :=
  budget.simplify pD de ht
    (one_block_density hn hk lq lc pc many mix dz pD pw prec fam dA tree hr bound)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
