import BoundedPrimes.ColumnState

/-! Two levels of block iteration suffice for the pair of column states. Derive the available powers explicitly. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}


variable {S h m q r d : V} {F : WordField p}

variable {H L k Y : V}

lemma column_width_bound (large : 4 ≤ L) (poly : L^11 ≤ 2*H) (bound : w ≤ 2*L) :
    2*(w*w+w*w)*(w*w+w*w) ≤ H := by
  have t := times_le bound bound
  have u := add_le_add t t
  have lp : 256 ≤ L^7 := by
    have d : (256 : V) ≤ 4^7 :=
      le_self_add.trans_eq (show (256 : V)+16128 = 4^7 by grind only)
    exact d.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) large 7)
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  calc
    _ ≤ 2*(2*(2*L*(2*L)+2*L*(2*L))*(2*L*(2*L)+2*L*(2*L))) :=
      Arithmetic.mul_le_mul_left (times_le (Arithmetic.mul_le_mul_left u) u)
    _ = 256*L^4 := by grind only
    _ ≤ L^7*L^4 := Arithmetic.mul_le_mul_right lp
    _ = L^11 := by rw [← pow_add]
    _ ≤ _ := poly

lemma two_level_blocks (hp : Exponential H Y) (pos : 0 < k) (fit : 2*k*k ≤ H) :
    ∃ r M, 0 < r ∧ H ≤ r^2 ∧ Exponential (k*r) M := by
  let r := H/k
  have lo : 2*k ≤ r := by
    have t := div_monotone fit k
    rwa [mul_comm (2*k) k, div_mul_right _ pos] at t
  have pr : 0 < r := (mul_pos zero_lt_two pos).trans_le lo
  obtain ⟨M,⟨_,hM⟩,_⟩ := power_initial_segment hp (mul_div_le H k)
  refine ⟨r,M,pr,?_,hM⟩
  have step : r+1 ≤ 2*r := by rw [two_mul]; exact add_le_add_right (pos_iff_one_le.mp pr) _
  calc
    H ≤ k*(r+1) := (lt_mul_div H pos).le
    _ ≤ k*(2*r) := Arithmetic.mul_le_mul_left step
    _ = 2*k*r := by grind only
    _ ≤ r*r := Arithmetic.mul_le_mul_right lo
    _ = r^2 := (sq _).symm

lemma column_blocks (large : (fieldThreshold 1 : V) ≤ log Y)
    (bound : w ≤ 2*ceilingLog (log Y)) (pos : 0 < w) :
    ∃ S r M, Exponential (w*w) S ∧ 0 < r ∧ log Y ≤ r^2 ∧
      Exponential ((w*w+w*w)*r) M := by
  have l : (2 : V)+((2^fieldFloor 1 : ℕ) : V) ≤ log Y := by
    simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log Y := le_trans le_self_add l
  obtain ⟨U,hu,low,cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor 1)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+2*1 ≤ ceilingLog (log Y) := by
    simpa only [fieldFloor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  obtain ⟨_,_,hb,_⟩ := log_pos (zero_lt_two.trans_le (h.trans (log_le_self _)))
  obtain ⟨r,M,pr,len,hM⟩ := two_level_blocks hb ((mul_pos pos pos).trans_le le_self_add)
    (column_width_bound four poly bound)
  have room : w*w ≤ (w*w+w*w)*r := le_self_add.trans
    (le_mul_of_one_le_right (Arithmetic.zero_le _) (pos_iff_one_le.mp pr))
  obtain ⟨S,⟨_,hS⟩,_⟩ := power_initial_segment hM room
  exact ⟨S,r,M,hS,pr,len,hM⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
