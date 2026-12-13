import BoundedPrimes.PigeonRadix

/-! Explicit polynomial bounds for all error terms in the interval proof. -/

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


lemma radix_small (big : 65536 ≤ q) (a : ℕ) (ha : a ≤ 65536) : (a : V) ≤ q :=
  (Nat.cast_le.mpr ha).trans (by simpa only [Nat.cast_ofNat] using big)

lemma fee_plus {a : ℕ} (two : 2 ≤ q) (hx : x ≤ q^a) (hy : y ≤ q^a) :
    x+y ≤ q^(a+1) := by
  rw [pow_succ,mul_comm]
  exact (add_le_add hx hy).trans (by rw [← two_mul]; exact Arithmetic.mul_le_mul_right two)

lemma fee_times {a b : ℕ} (hx : x ≤ q^a) (hy : y ≤ q^b) : x*y ≤ q^(a+b) := by
  rw [pow_add]
  exact times_le hx hy

lemma radix_height (big : 65536 ≤ q) (hq : Exponential (2*u) q) :
    12+2*(256*(64*(2*u)))+10 ≤ q^2 := by
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  have c : 32790 ≤ q := by simpa only [Nat.cast_ofNat] using radix_small big 32790 (by decide)
  calc
    _ = 22*1 + 32768*(2*u) := by grind only
    _ ≤ 22*q + 32768*q := add_le_add (Arithmetic.mul_le_mul_left one)
      (Arithmetic.mul_le_mul_left hq.lt.le)
    _ = 32790*q := by grind only
    _ ≤ q^2 := by rw [sq]; exact Arithmetic.mul_le_mul_right c

lemma radix_loss (big : 65536 ≤ q) (height : h ≤ q^2) : densityLoss q h ≤ q^8 := by
  have two : 2 ≤ q := by simpa using radix_small big 2 (by decide)
  have one := one_lt_two.le.trans two
  have three : 3 ≤ q^1 := by simpa using radix_small big 3 (by decide)
  have six : 6 ≤ q := by simpa using radix_small big 6 (by decide)
  have next (a : ℕ) (e : 1 ≤ a) : q ≤ q^a := by simpa using pow_le_pow_right₀ one e
  have qq : q*q ≤ q^2 := (sq _).symm.le
  have c := fee_plus two (fee_times three height) (six.trans (next 3 (by decide)))
  have b := fee_plus two (next 3 (by decide)) (fee_plus two (one.trans (next 2 (by decide))) qq)
  have a := fee_plus two ((fee_times (next 1 le_rfl) height).trans
    (pow_le_pow_right₀ one (by decide : 1+2 ≤ 4))) b
  have d := fee_plus two (a.trans (pow_le_pow_right₀ one (by decide : 4+1 ≤ 6))) (fee_times qq c)
  exact fee_plus two d (next 7 (by decide))

lemma radix_depth (big : 65536 ≤ q) (len : J ≤ q) : 2*J+2 ≤ q^2 := by
  have four : 4 ≤ q := by simpa using radix_small big 4 (by decide)
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  calc
    _ = 2*J+2*1 := by rw [mul_one]
    _ ≤ 2*q+2*q := add_le_add (Arithmetic.mul_le_mul_left len) (Arithmetic.mul_le_mul_left one)
    _ = 4*q := by grind only
    _ ≤ q^2 := by rw [sq]; exact Arithmetic.mul_le_mul_right four

theorem radix_budget (big : 65536 ≤ q) (hq : Exponential (2*u) q) :
    DensityBudget (q^64) (12+2*(256*(64*(2*u)))+10) q (q^12) (q^20) := by
  have two : 2 ≤ q^1 := by simpa using radix_small big 2 (by decide)
  have eight : 8 ≤ q^1 := by simpa using radix_small big 8 (by decide)
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  have pos := hq.range_pos
  refine ⟨pow_pos pos _,pow_pos pos _,pow_pos pos _,?_,?_⟩
  · rw [← pow_mul]
    exact (fee_times (fee_times eight (le_refl (q^20))) (sq q).symm.le).trans
      (pow_le_pow_right₀ one (by decide : 1+20+2 ≤ 12*2))
  · exact (fee_times (fee_times two (le_refl (q^20)))
      (radix_loss big (radix_height big hq))).trans
      (pow_le_pow_right₀ one (by decide : 1+20+8 ≤ 64))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
