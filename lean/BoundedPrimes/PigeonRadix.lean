import BoundedPrimes.PigeonScale

/-! A short binary radix covering the precision and the length of the domain. -/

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


theorem pigeon_radix (hm : 0 < m) (short : Brief r) :
    ∃ u q, Pow2 u ∧ Exponential (2*u) q ∧ Brief q ∧
      65536 ≤ q ∧ log m+1 ≤ q ∧ r+1 ≤ q := by
  obtain ⟨X,d,_,le⟩ := short
  let Y := X+2*m+((2^fieldThreshold (d+16) : ℕ) : V)
  have size := (standard_power (V := V) (fieldThreshold (d+16))).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold (d+16) : ℕ) : V) ≤ Y from le_add_self))
  have top : log m+1 ≤ log Y := (level_pow m).succ.log_eq_of_exp.ge.trans
    (log_monotone (show 2*level m ≤ Y from (Arithmetic.mul_le_mul_left (level_spec hm).1).trans
      (le_add_self.trans le_self_add)))
  have large : 2 ≤ log Y := (le_self_add.trans
    (show (2 : V)+((2^fieldFloor (d+16) : ℕ) : V) ≤ log Y by
      simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using size))
  have one := one_lt_two.le.trans large
  obtain ⟨u,p,pw,_,_,hp,low,small,_⟩ := decoder_field (d+16) (by omega) size
  have l : log Y ≤ p := by
    simpa only [pow_one] using (pow_le_pow_right₀ one (show 1 ≤ d+16 by omega)).trans low
  have pl : 2 ≤ p := large.trans l
  have lr : r ≤ p := le.trans ((pow_le_pow_left₀ (Arithmetic.zero_le _)
    (log_monotone (show X ≤ Y from le_self_add.trans le_self_add)) d).trans
      ((pow_le_pow_right₀ one (Nat.le_add_right _ _)).trans low))
  have high : (65536 : V) ≤ p := by
    have e : (65536 : V) = 2^16 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → V) (show (65536 : ℕ) = 2^16 by decide)
    rw [e]
    exact (pow_le_pow_left₀ (Arithmetic.zero_le _) large 16).trans
      ((pow_le_pow_right₀ one (Nat.le_add_left _ _)).trans low)
  have step : p+1 ≤ p*p := calc
    _ ≤ p+p := add_le_add_right (one_lt_two.le.trans pl) _
    _ = 2*p := (two_mul p).symm
    _ ≤ p*p := Arithmetic.mul_le_mul_right pl
  have b := brief_of_bound small
  exact ⟨u,p*p,pw,by rw [two_mul]; exact hp.add_mul hp,b.mul b,
    high.trans (le_self_add.trans step),top.trans (l.trans (le_self_add.trans step)),
    (add_le_add_left lr _).trans step⟩

theorem pigeon_round (hm : 0 < m) (pw : Pow2 u) (hq : Exponential (2*u) q)
    (len : log m+1 ≤ q) :
    ∃ J R, J ≤ q ∧ Exponential (2*u*J) R ∧ m ≤ R ∧ R ≤ m*q := by
  let J := log m/(2*u) + 1
  obtain ⟨v,⟨l,hv⟩,_⟩ := power_initial_segment (level_pow m) (mul_div_le (log m) (2*u))
  have hr : Exponential (2*u*J) (v*q) := by
    rw [show J = log m/(2*u)+1 from rfl,mul_add,mul_one]
    exact hv.add_mul hq
  exact ⟨J,v*q,(add_le_add_left (div_le _ _) 1).trans len,hr,
    ((hr.lt_iff_log_lt hm).mpr (lt_mul_div _ (mul_pos zero_lt_two pw.pos))).le,
    Arithmetic.mul_le_mul_right (l.trans (level_spec hm).1)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
