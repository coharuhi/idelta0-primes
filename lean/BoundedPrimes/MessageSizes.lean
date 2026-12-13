import BoundedPrimes.SectionSix

/-! The paper's b = 2^20(C+1)H. Reserve a further factor X for the anchor
in either predictor range and count all b(b+1) message locations. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X H b B R v : V} {q : ℕ}

def messageFactor (C : ℕ) := 2^20*(C+1)
noncomputable def messageLength (X : V) (C : ℕ) := log X * (messageFactor C : V)

theorem message_power (C : ℕ) (pos : 0 < X) : ∃ B, Exponential (messageLength X C) B := by
  obtain ⟨U, _, hu, _⟩ := log_pos pos
  exact ⟨_, power_scale hu _⟩

lemma locations_bound (base : 2 ≤ H) (size : b ≤ H^2) :
    (b+1)*b < H^12 := by
  have hh : 1 < H := lt_of_lt_of_le one_lt_two base
  have le : 1 ≤ H^2 := one_le_pow₀ hh.le
  have left : b+1 ≤ H^3 := calc
    _ ≤ H^2+H^2 := (add_le_add_left size 1).trans (add_le_add_right le _)
    _ = 2*H^2 := (two_mul _).symm
    _ ≤ H*H^2 := Arithmetic.mul_le_mul_right base
    _ = H^3 := by rw [pow_succ H 2, mul_comm]
  apply lt_of_le_of_lt (times_le left size)
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

theorem message_space (C : ℕ) (base : 2 ≤ log X)
    (fit : 2*(q+1) ≤ messageFactor C) (hb : Exponential (messageLength X C) B) :
    X^q * X ≤ B := by
  have one := one_lt_two.le.trans base
  obtain ⟨U, _, hu, lt⟩ := log_pos (lt_of_lt_of_le (zero_lt_one.trans_le one) (log_le_self X))
  have small : log X+1 ≤ log X*2 := by rw [mul_two]; exact add_le_add_right one _
  have f : (2 : V)*((q+1 : ℕ) : V) ≤ (messageFactor C : V) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := V)).mpr fit
  have le : (log X+1)*((q+1 : ℕ) : V) ≤ messageLength X C := by
    apply le_trans (Arithmetic.mul_le_mul_right small)
    rw [mul_assoc]
    exact Arithmetic.mul_le_mul_left f
  rw [← pow_succ]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le _).trans
    ((power_scale hu.succ (q+1)).monotone_le hb le)

theorem message_locations (C : ℕ) (base : 2 ≤ log X)
    (big : (messageFactor C : V) ≤ log X) :
    0 < messageLength X C ∧ (messageLength X C+1)*messageLength X C < (log X)^12 := by
  have m : (0 : V) < (messageFactor C : V) := by
    have h : 0 < messageFactor C := by unfold messageFactor; omega
    simpa using (Nat.cast_lt (α := V)).mpr h
  exact ⟨mul_pos (lt_of_lt_of_le zero_lt_two base) m, locations_bound base
    (by rw [sq]; exact Arithmetic.mul_le_mul_left big)⟩

lemma rate_to_count (h : 0 < H) (rate : H^12*v ≤ R) : v ≤ R/H^12 := by
  have e := div_monotone rate (H^12)
  rwa [div_mul_right _ (pow_pos h 12)] at e

lemma rate_to_total {m : V} (h : 0 < R) (size : m < H^12) : m*(R/H^12) < R := by
  rcases (Arithmetic.zero_le (R/H^12)).eq_or_lt with z | pos
  · rwa [← z, mul_zero]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right size pos) (mul_div_le _ _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
