import BoundedPrimes.CurveLabels

/-! At every allowed width whose word space is short, the full multiplication certificate exists. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}


theorem short_field (pw : Pow2 w) (hp : Exponential w p) (short : Brief p) :
    Nonempty (WordField p) := by
  obtain ⟨X,d,_,top⟩ := short
  let Y := X+((2^fieldThreshold d : ℕ) : V)
  have large := (standard_power (V := V) (fieldThreshold d)).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold d : ℕ) : V) ≤ Y from le_add_self))
  have l : (2 : V)+((2^fieldFloor d : ℕ) : V) ≤ log Y := by
    simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log Y := le_trans le_self_add l
  obtain ⟨U,hu,low,cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor d)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+2*(d : V) ≤ ceilingLog (log Y) := by
    simpa only [fieldFloor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  have dl : (d : V) ≤ ceilingLog (log Y) := le_two_mul_left.trans (le_add_self.trans floor)
  have lx : log X ≤ U := (log_monotone (show X ≤ Y from le_self_add)).trans low
  have bound := (hp.monotone_le_iff (power_scale hu d)).mpr
    (top.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lx d))
  have width : w ≤ ceilingLog (log Y)^2 := by
    rw [sq]
    exact bound.trans (Arithmetic.mul_le_mul_left dl)
  have pos : 0 < Y := zero_lt_two.trans_le (h.trans (log_le_self _))
  obtain ⟨_,_,hb,_⟩ := log_pos pos
  obtain ⟨A,⟨_,hA⟩,_⟩ := power_initial_segment hb (certificate_size four poly pw width)
  exact binary_field pw hp hA

lemma Brief.pow_nat (h : Brief p) (m : ℕ) : Brief (p^m) := by
  induction m with
  | zero => simpa using (standard_brief (V := V) 1)
  | succ m ih => rw [pow_succ]; exact ih.mul h

theorem walk_word_space (pw : Pow2 j) (hp : Exponential j p) (short : Brief p) :
    ∃ b, Exponential (4*(256*j)) b ∧ Brief b ∧ Nonempty (WordField b) := by
  have ex : Exponential (4*(256*j)) (p^1024) := by
    have e : 4*(256*j) = j*((1024 : ℕ) : V) := by rw [Nat.cast_ofNat]; grind only
    rw [e]
    exact power_scale hp 1024
  have h : Exponential (10 : V) 1024 := by
    simpa only [show (2^10 : ℕ) = 1024 by decide,Nat.cast_ofNat] using (standard_power (V := V) 10)
  have j2 := exponential_of_pow2 pw
  have w : Pow2 (4*(256*j)) := by
    rw [show 4*(256*j) = 1024*j by grind only]
    exact (h.add_mul j2).range_pow2
  exact ⟨_,ex,short.pow_nat _,short_field w ex (short.pow_nat _)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
