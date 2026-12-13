import BoundedPrimes.Design

/-!
Numerical lemmas for the first design. Fractional powers are expressed
by inequalities on squares or cubes. All lengths are model elements.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {H L U n w e k K M Q B D E : V}

/-- L is the ceiling of log₂ H for H > 1. -/
noncomputable def ceilingLog (H : V) := log (H - 1) + 1

lemma ceiling_spec (hH : 1 < H) :
    ∃ U, Exponential (ceilingLog H) U ∧ H ≤ U ∧ U ≤ 2*H := by
  have h : 0 < H-1 := lt_of_not_ge (fun le => hH.not_ge
    (sub_eq_zero_iff_le.mp (le_antisymm le (Arithmetic.zero_le _))))
  obtain ⟨v, l, hv, lt⟩ := log_pos h
  have b := succ_le_iff_lt.mpr lt
  rw [sub_add_self_of_le hH.le] at b
  exact ⟨_, hv.succ, b, Arithmetic.mul_le_mul_left (l.trans (sub_le_self _ _))⟩

lemma standard_power (k : ℕ) : Exponential (k : V) ((2^k : ℕ) : V) := by
  simpa using power_scale (V := V) Exponential.exponential_one_two k

lemma cube_lengths (hn : 1 ≤ n) (size : n^3 ≤ H) : n ≤ H ∧ n^2 ≤ H := by
  have le : n^2 ≤ H := le_trans (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)) size
  exact ⟨le_trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ hn (by decide : 1 ≤ 2))) le, le⟩

lemma quarter_bounds (big : 4 ≤ L) (he : e = L/4) :
    1 ≤ e ∧ 4*e ≤ L ∧ L < 4*2*e := by
  subst e
  have h := div_monotone big 4
  rw [div_self zero_lt_four] at h
  refine ⟨h, mul_div_le _ _, lt_of_lt_of_le (lt_mul_div L zero_lt_four) ?_⟩
  rw [mul_assoc, two_mul]
  exact Arithmetic.mul_le_mul_left (add_le_add_right h _)

/-- The table bound from (3) in integral form. -/
theorem first_table (hu : Exponential L U) (cap : U ≤ 2*H)
    (big : 4 ≤ L) (size : n^3 ≤ H) (he : e = L/4) (pe : Exponential e E) :
    (n*E)^3 ≤ H^2 := by
  obtain ⟨pos, le, _⟩ := quarter_bounds big he
  have l : e+e+e+1 ≤ L := by
    refine le_trans (add_le_add_right pos _) (le_trans ?_ le)
    rw [← two_mul_two_eq_four, mul_assoc, two_mul, two_mul, add_assoc]
  have p := ((pe.add_mul pe).add_mul pe).succ.monotone_le hu l
  have e3 : E^3 ≤ H := by
    rw [pow_succ, sq]
    exact (mul_le_mul_iff_right₀ zero_lt_two).mp (p.trans cap)
  rw [mul_pow, sq H]
  exact (Arithmetic.mul_le_mul_right size).trans (Arithmetic.mul_le_mul_left e3)

lemma agreement_cost (big : 4 ≤ L) (wide : w ≤ K*L) (he : e = L/4)
    (bits : k = (K+2)*(4*2)) : L + w < k*e := by
  have h := (quarter_bounds big he).2.2
  calc
    L+w ≤ L+K*L := add_le_add_right wide _
    _ = (K+1)*L := by rw [add_mul, one_mul, add_comm]
    _ ≤ (K+2)*L := Arithmetic.mul_le_mul_right (add_le_add_right one_lt_two.le _)
    _ < (K+2)*(4*2*e) :=
      mul_lt_mul_of_pos_left h (lt_of_lt_of_le zero_lt_two le_add_self)
    _ = k*e := by rw [bits, ← mul_assoc]

/-- More candidates than the union bound for all previous words. -/
theorem first_room (hu : Exponential L U) (hn : n ≤ U)
    (hm : Exponential w M) (hb : Exponential (k*w) B)
    (hd : Exponential (k*(w-e)) D) (ew : e ≤ w) (cost : L+w < k*e) :
    n*(M*D) < B := by
  have l : L+w+k*(w-e) < k*w := by
    refine lt_of_lt_of_eq (add_lt_add_left cost _) ?_
    rw [← mul_add, add_tsub_self_of_le ew]
  rw [← mul_assoc]
  exact lt_of_le_of_lt (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right hn))
    (((hu.add_mul hm).add_mul hd).monotone hb l)

/-- The full list fits in H bits. The hypothesis on the fourth power
will follow from the numerical cutoff for the ceiling logarithm. -/
theorem first_list_bound (cap : U ≤ 2*H) (fourth : L^4 ≤ U)
    (wide : w ≤ K*L) (small : 2*(k*K) ≤ L) (size : n^2 ≤ H) :
    k*w*n ≤ H := by
  let g := k*K
  have lg : g ≤ L := le_trans le_two_mul_left small
  have sqg : 2*g*g ≤ L*L :=
    (Arithmetic.mul_le_mul_right small).trans (Arithmetic.mul_le_mul_left lg)
  have bound : 2*(g*L)^2 ≤ 2*H := calc
    2*(g*L)^2 = 2*g*g * L^2 := by rw [mul_pow, sq g, ← mul_assoc, ← mul_assoc]
    _ ≤ L*L * L^2 := Arithmetic.mul_le_mul_right sqg
    _ = L^4 := by rw [← sq, ← pow_add]
    _ ≤ 2*H := fourth.trans cap
  have b : (g*L)^2 ≤ H := (mul_le_mul_iff_right₀ zero_lt_two).mp bound
  have kw : k*w ≤ g*L := by
    unfold g
    rw [mul_assoc]
    exact Arithmetic.mul_le_mul_left wide
  apply Arithmetic.sq_le_sq.mp
  rw [mul_pow, sq H]
  exact (Arithmetic.mul_le_mul_right ((Arithmetic.sq_le_sq.mpr kw).trans b)).trans
    (Arithmetic.mul_le_mul_left size)

/-- An available power at the ceiling logarithm yields powers at all
smaller multiples of that logarithm by a standard integer. -/
theorem scaled_length (hu : Exponential L U) (cap : U ≤ 2*H)
    (hH : 2 ≤ H) (p : ℕ) {j : V} (l : j ≤ L*(p : V)) :
    ∃ B, Exponential j B ∧ B ≤ H^(2*p) := by
  obtain ⟨b, ⟨lb, hp⟩, _⟩ := power_initial_segment (power_scale hu p) l
  have le : U ≤ H^2 := by
    rw [sq]
    exact cap.trans (Arithmetic.mul_le_mul_right hH)
  refine ⟨b, hp, lb.trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (Arithmetic.zero_le _) le p

end FFL.FirstOrder.Arithmetic.BoundedPrimes
