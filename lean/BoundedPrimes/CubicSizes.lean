import BoundedPrimes.IntegerDesign
import BoundedPrimes.FirstPass

/-! The largest coordinate of any row is below w^4·B. Taking B at the
fourth-root scale leaves room to absorb w and the fixed length factor. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X w M n C B L U H v : V} {a : ℕ}

lemma times_le {x y u v : V} (h : x ≤ u) (k : y ≤ v) : x*y ≤ u*v :=
  (Arithmetic.mul_le_mul_right h).trans (Arithmetic.mul_le_mul_left k)

lemma cubic_radix (hu : Exponential L U) (low : H ≤ U) (cap : U ≤ 2*H)
    (hc : 1 ≤ C) (nle : n ≤ C*H) :
    ∃ v, 0 < v ∧ v^4 ≤ 2*H ∧ n ≤ (C*(2*v))^4 := by
  obtain ⟨v, ⟨_, hv⟩, _⟩ := power_initial_segment hu (div_le L 4)
  have small := (power_scale hv 4).monotone_le hu (by
    simpa only [Nat.cast_ofNat] using div_mul_le L 4)
  have large := hu.monotone_le (power_scale hv.succ 4) (by
    simpa only [Nat.cast_ofNat, mul_comm] using (lt_mul_div L zero_lt_four).le)
  refine ⟨v, hv.range_pos, small.trans cap, ?_⟩
  rw [mul_pow]
  exact nle.trans (times_le (by simpa using
    (pow_le_pow_right₀ hc (by decide : 1 ≤ 4))) (low.trans large))

lemma cubic_length (base : 2 ≤ L) (cl : C ≤ L) (width : w ≤ L^2) :
    w*(C*(2*v)*w^3) ≤ L^10*v := by
  calc
    _ ≤ L^2*(L*(L*v)*(L^2)^3) :=
      times_le width (times_le (times_le cl (times_le base le_rfl))
        (pow_le_pow_left₀ (Arithmetic.zero_le _) width 3))
    _ = _ := by
      rw [← pow_mul, show L^10 = (L^2*(L*L))*L^(2*3) by
        rw [← sq L, ← pow_add, ← pow_add]]
      ac_rfl

lemma cubic_seed (base : 2 ≤ L) (poly : L^124 ≤ 2*H)
    (width : w ≤ L^2) (cl : C ≤ L) (radix : v^4 ≤ 2*H) :
    (w*(C*(2*v)*w^3))^3 ≤ H := by
  have p : L^123 ≤ H := by
    apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
    apply le_trans (Arithmetic.mul_le_mul_right base)
    rwa [mul_comm, ← pow_succ]
  have bound : (L^10*v)^12 ≤ H^4 := calc
    _ = L^120*(v^4)^3 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ L^120*(L*H)^3 := Arithmetic.mul_le_mul_left
      (pow_le_pow_left₀ (Arithmetic.zero_le _) (radix.trans (Arithmetic.mul_le_mul_right base)) 3)
    _ = L^123*H^3 := by rw [mul_pow, ← mul_assoc, ← pow_add]
    _ ≤ H*H^3 := Arithmetic.mul_le_mul_right p
    _ = H^4 := by rw [pow_succ H 3, mul_comm]
  apply Arithmetic.sq_le_sq.mp
  apply Arithmetic.sq_le_sq.mp
  rw [← pow_four_eq_sq_sq, ← pow_four_eq_sq_sq, ← pow_mul]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) (cubic_length base cl width) 12).trans bound

theorem second_design (room : CountRoom X a) (hm : Exponential w M)
    (short : M ≤ (log X)^a) (high : 1 < log X)
    (large : (124 : V)*(2*124+4) ≤ ceilingLog (log X))
    (base : 2 ≤ ceilingLog (log X))
    (hc : 1 ≤ C) (cl : C ≤ ceilingLog (log X))
    (width : w ≤ ceilingLog (log X)^2) (nle : n ≤ C*log X) (pos : 1 ≤ w) :
    ∃ B, 0 < B ∧ n ≤ B^4 ∧ 1 ≤ w*(B*w^3) ∧ (w*(B*w^3))^3 ≤ log X ∧
      Design n w (w*(B*w^3)) 4 (graphSet (B*w^3) (cubicRow B)) := by
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec high
  have poly := (polynomial_lt_power hu 124 (by decide) (by
    simpa only [Nat.cast_ofNat] using large)).le.trans cap
  obtain ⟨v, pv, radix, bound⟩ := cubic_radix hu low cap hc nle
  have pb := mul_pos (pos_iff_one_le.mpr hc) (mul_pos zero_lt_two pv)
  have pw := pos_iff_one_le.mpr pos
  exact ⟨_, pb, bound, pos_iff_one_le.mp (mul_pos pw (mul_pos pb (pow_pos pw 3))),
    cubic_seed base poly width cl radix,
    integer_design room hm (hm.lt.le.trans short) pb bound⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
