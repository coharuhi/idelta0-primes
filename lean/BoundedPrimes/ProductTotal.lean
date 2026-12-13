import BoundedPrimes.FiveCalls

/-! Existence of a short proof of every multiplication. The width is an
element of the model. The only induction over it is bounded induction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q A L H p x y q w : V}

theorem extend_products (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (pq : Pow2 q) (gt : 1 < q) (h : 0 < w) (le : (w+w)^3 ≤ L)
    (room : ∀ a b c, a < q*q → b < q*q → c < q*q → claimWord (q*q) a b c < Q)
    (prev : HasProducts k Q A (w^3) q) :
    HasProducts k Q A ((w+w)^3) (q*q) := by
  intro x hx y hy
  have xl := mod_lt x pq.pos
  have yl := mod_lt y pq.pos
  have xr : x/q < q := div_lt_of_lt_mul hx
  have yr : y/q < q := div_lt_of_lt_mul hy
  obtain ⟨a, a₀, a₁⟩ := prev _ xl _ yl
  obtain ⟨b, b₀, b₁⟩ := prev _ xl _ yr
  obtain ⟨c, c₀, c₁⟩ := prev _ xr _ yl
  obtain ⟨d, d₀, d₁⟩ := prev _ xr _ yr
  obtain ⟨e, e₀, e₁⟩ := prev _ (half_below pq.pos) _ d₀
  have small := recombine_small (c := c) (d := d) (e := e) pq a₀ b₀
  refine ⟨_, small, certificate_five product_positive hq ha le (five_calls_fit h)
    a₁ b₁ c₁ d₁ e₁ (room x y _ hx hy small) ?_⟩
  rw [rule_at]
  refine Or.inr ⟨q, le_mul_self_of_pos_right pq.pos, gt, rfl, a, a₀, b, b₀, c, c₀, d, d₀, e, e₀,
    Or.inl (Or.inl (Or.inl rfl)), Or.inl (Or.inl (Or.inr rfl)), Or.inl (Or.inr (Or.inl rfl)),
    Or.inl (Or.inr (Or.inr rfl)), Or.inr rfl, rfl⟩

lemma one_bit_product (hx : x < 2) (hy : y < 2) : x*y < 2 := by
  have l : y ≤ 1 := lt_succ_iff_le.mp (by rwa [one_add_one_eq_two])
  exact lt_of_le_of_lt (by simpa using (Arithmetic.mul_le_mul_left (a := x) l) :
    x*y ≤ x) hx

theorem product_total (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (room : ∀ p ≤ H, ∀ x < p, ∀ y < p, ∀ z < p, claimWord p x y z < Q)
    (w : V) (pw : Pow2 w) (le : w^3 ≤ L) :
    ∀ p ≤ H, Exponential w p → HasProducts k Q A (w^3) p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert pw le
  induction w using ISigma0.order_induction
  · definability
  case ind w ih =>
    intro pw le p lp hp
    rcases Pow2.elim'.mp pw with rfl | ⟨_, u, rfl, pu⟩
    · have eq := hp.uniq Exponential.exponential_one_two
      subst p
      rw [one_pow] at le ⊢
      intro x hx y hy
      have l := one_bit_product hx hy
      exact ⟨_, l, certificate_unit hq ha le (room _ lp _ hx _ hy _ l)
        ((rule_at _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩))⟩
    · have lt := lt_mul_of_one_lt_left pu.pos one_lt_two
      have prev := ih u lt pu ((pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le 3).trans le)
      obtain ⟨q, ⟨l, pe⟩, _⟩ := power_initial_segment hp lt.le
      have old := prev _ (l.trans lp) pe
      rw [two_mul] at hp le ⊢
      have eq := hp.uniq (pe.add_mul pe)
      subst p
      exact extend_products hq ha pe.range_pow2 (lt_of_le_of_lt (pos_iff_one_le.mp pu.pos) pe.lt)
        pu.pos le (fun a b c ha hb hc => room _ lp a ha b hb c hc) old

end FFL.FirstOrder.Arithmetic.BoundedPrimes
