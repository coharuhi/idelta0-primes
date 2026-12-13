import BoundedPrimes.PigeonBudget

/-! Instantiate the tree, walk, block and cube parameters using one short radix. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}


variable {R : V}

theorem pigeon_instance (pw : Pow2 u) (hq : Exponential (2*u) q)
    (short : Brief q) (big : 65536 ≤ q) (len : J ≤ q) (hr : Exponential (2*u*J) R) :
    PigeonScale (q^12*R) (u*12+u*J) u J (64*(2*u)) (R^65536) q (q^64) (q^12) (q^20) := by
  have two : 2 ≤ q := by simpa using radix_small big 2 (by decide)
  have one := one_lt_two.le.trans two
  have rate : Exponential (64*(2*u)) (q^64) := by
    rw [mul_comm]
    simpa only [Nat.cast_ofNat] using power_scale hq 64
  have lo : 2 ≤ u*12 := calc
    2 ≤ (12 : V) := by simpa only [Nat.cast_ofNat] using
      (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 12)
    _ ≤ u*12 := le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp pw.pos)
  have bin : Pow2 (64*(2*u)) := by
    have a := ((standard_power (V := V) 7).add_mul (exponential_of_pow2 pw)).range_pow2
    have e : 64*(2*u) = ((2^7 : ℕ) : V)*u := by
      rw [show (2^7 : ℕ) = 128 from rfl,Nat.cast_ofNat]
      grind only
    rwa [e]
  have k : (1 : V) ≤ 65535 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using (Nat.cast_le (α := V)).mpr (by decide : 1 ≤ 65535)
  have more : 2*u < 4*(256*(64*(2*u))) := calc
    _ < 2*u+65535*(2*u) := lt_add_of_pos_right _
      (mul_pos (pos_iff_one_le.mpr k) (mul_pos zero_lt_two pw.pos))
    _ = _ := by grind only
  refine ⟨⟨?_,add_le_add_left lo _⟩,bin,rate,short.pow_nat _,?_,hq,two,more,
    radix_budget big hq,?_,?_,?_⟩
  · have h := (power_scale hq 12).add_mul hr
    rw [Nat.cast_ofNat,show 2*u*12+2*u*J = 2*(u*12+u*J) by grind only] at h
    exact h
  · have e : 4*(256*(64*(2*u))*J) = 2*u*J*((65536 : ℕ) : V) := by
      rw [Nat.cast_ofNat]
      grind only
    rw [e]
    exact power_scale hr 65536
  · rw [stageSize,← mul_assoc,drop_eq hr,mul_comm,div_mul_right _ hr.range_pos]
  · have h := (add_le_add_right (one_lt_two.le : (1 : V) ≤ 2) (2*J)).trans (radix_depth big len)
    exact (fee_times (le_refl (q^12)) h).trans (pow_le_pow_right₀ one (by decide : 12+2 ≤ 20))
  · have e : q ≤ q^1 := (pow_one _).symm.le
    exact (fee_times (fee_plus two (one.trans e) e) (le_refl (q^20))).trans
      (pow_le_pow_right₀ one (by decide : 1+1+20 ≤ 64))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
