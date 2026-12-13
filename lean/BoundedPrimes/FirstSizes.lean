import BoundedPrimes.DesignBounds

/-! Supply the power witnesses for the masks, candidates, packed lists
and seed space of the first design. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X L U n w e k K Q : V} {p : ℕ}

structure FirstSizes (X L n w k Q e : V) (p : ℕ) : Prop where
  table : ∃ E, Exponential e E ∧ (n*E)^3 ≤ (log X)^2
  length : w*Q ≤ L*(p : V)
  seeds : ∃ S, Exponential (w*Q) S ∧ S ≤ (log X)^(2*p)
  codes : ∃ B, Exponential (k*w) B ∧ B ≤ (log X)^(2*p) ∧
    ∃ T ≤ X, Exponential (k*w*n) T ∧ ∃ z < T, Design n w (w*Q) e (wordSets k Q w B z)

/-- The hypotheses here involve only the working lengths and their
standard coefficients. In particular no power witness for the whole
list or for the seed has to be provided. -/
theorem first_at_ceiling (room : CountRoom X (2*p)) (hH : 2 ≤ log X)
    (hu : Exponential L U) (low : log X ≤ U) (cap : U ≤ 2*log X)
    (big : 4 ≤ L) (fourth : L^4 ≤ U) (small : 2*(k*K) ≤ L)
    (bits : k = (K+2)*(4*2)) (hq : Exponential k Q) (scale : (p : V) = K*Q)
    (base : L ≤ w) (wide : w ≤ K*L) (he : e = L/4)
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    FirstSizes X L n w k Q e p := by
  obtain ⟨le, sqn⟩ := cube_lengths hn size
  have ew : e ≤ w := by rw [he]; exact (div_le _ _).trans base
  have bound : w*Q ≤ L*(p : V) := by
    rw [scale, ← mul_assoc, mul_comm L K]
    exact Arithmetic.mul_le_mul_right wide
  have long : k*w ≤ L*(p : V) := by
    apply le_trans _ bound
    rw [mul_comm k w]
    exact Arithmetic.mul_le_mul_left hq.lt.le
  obtain ⟨B, hb, short⟩ := scaled_length hu cap hH p long
  have kpos : 0 < k := by
    rw [bits]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  obtain ⟨M, ⟨lm, hm⟩, _⟩ := power_initial_segment hb (le_mul_self_of_pos_left kpos)
  obtain ⟨D, _, hd⟩ := place_exists hb (sub_le_self w e)
  obtain ⟨E, ⟨_, pe⟩, _⟩ := power_initial_segment hm ew
  have rows := ((le.trans low).trans (hu.monotone_le hm base)).trans (lm.trans short)
  have cost := agreement_cost big wide he bits
  have space := first_room hu (le.trans low) hm hb hd ew cost
  have list := first_list_bound cap fourth wide small sqn
  obtain ⟨b, lb, hex, _⟩ := log_pos room.pos
  obtain ⟨T, ⟨lt, ht⟩, _⟩ := power_initial_segment hex list
  exact ⟨⟨E, pe, first_table hu cap big size he pe⟩, bound, scaled_length hu cap hH p bound,
    B, hb, short, T, lt.trans lb, ht, first_design_explicit room hq hb hm hd ht ew
      short (lm.trans short) rows space⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
