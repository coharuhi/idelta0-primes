import BoundedPrimes.GridFamily

/-! Use extra high parameter bits independently of the vertex width. The requested precision can be any short model element. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N R D W X K a b : V}


theorem TestSupply.restrict (h : TestSupply n N K D W) (le : R ≤ K) :
    TestSupply n N R D W := by
  intro P dp
  obtain ⟨u,h⟩ := h P dp
  exact ⟨u,h.1,fun t ht => h.2 t (ht.trans_le le)⟩

theorem arbitrary_supply (hn : Exponential n N) (short : Brief a) (R : V) :
    ∃ D W, 0 < D ∧ 0 < W ∧ Brief D ∧ Brief W ∧ a ≤ W ∧ TestSupply n N R D W := by
  obtain ⟨X,d,_,le⟩ := short
  let L : V := ((2^curveThreshold 2 d : ℕ) : V)
  let Y := X+N+2*R+L+2
  have two : (2 : V) ≤ Y := le_add_self
  have xx : X ≤ Y := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have nx : N ≤ Y := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have rx : 2*R ≤ Y := le_add_self.trans (le_self_add.trans le_self_add)
  have lx : L ≤ Y := le_add_self.trans le_self_add
  have pos : 0 < log Y := pos_iff_one_le.mpr (log_two.ge.trans (log_monotone two))
  have large := (standard_power (V := V) (curveThreshold 2 d)).log_eq_of_exp.ge.trans
    (log_monotone lx)
  have width : n+log Y ≤ ((2 : ℕ) : V)*log Y := by
    rw [Nat.cast_ofNat,two_mul]
    exact add_le_add_left (hn.log_eq_of_exp.ge.trans (log_monotone nx)) _
  obtain ⟨M,K,D,hm,hk,_,dp,bd,s⟩ := uniform_counting 2 d (by decide) large width
  have eq := hm.uniq hn
  subst M
  obtain ⟨k,_,h,e⟩ := log_pos (zero_lt_two.trans_le two)
  have ek := h.uniq hk
  subst k
  have rk : R ≤ K := le_of_not_gt fun t =>
    (rx.trans_lt e).not_ge (Arithmetic.mul_le_mul_left t.le)
  exact ⟨D,(log Y)^d,dp,pow_pos pos _,brief_of_bound bd,
    brief_of_bound (X := Y) (d := d) le_rfl,
    le.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xx) _),
    TestSupply.restrict s rk⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
