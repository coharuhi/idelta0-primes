import BoundedPrimes.PigeonInstance

/-! The weak pigeonhole bound for any bounded-definable injection in any model of bounded induction. -/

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


lemma compression_precision (less : p ≤ m) (rate : r+1 ≤ k) (cost : k*m ≤ k*p+m) :
    r*m ≤ (r+1)*p := by
  let z := k-(r+1)
  have e : r+1+z = k := add_tsub_self_of_le rate
  rw [← e] at cost
  have h : z*p ≤ z*m := Arithmetic.mul_le_mul_left less
  exact le_of_balance (add_le_add cost h) (by grind only)

lemma compression_error (big : 65536 ≤ q) (len : J ≤ q) (cap : y ≤ m*q) :
    q^12*y*(2*J+2) ≤ q^15*m := calc
  _ ≤ q^12*(m*q)*q^2 := times_le (Arithmetic.mul_le_mul_left cap) (radix_depth big len)
  _ = (q^12*q^1*q^2)*m := by rw [pow_one]; ac_rfl
  _ = _ := by rw [← pow_add,← pow_add]

theorem weak_pigeonhole (cf : Compression m p f) (short : Brief r) : r*m ≤ (r+1)*p := by
  rcases le_or_gt m p with le|less
  · exact times_le le_self_add le
  have hm := (Arithmetic.zero_le _).trans_lt less
  obtain ⟨u,q,pw,hq,sm,big,size,rate⟩ := pigeon_radix hm short
  obtain ⟨J,R,len,hr,lo,cap⟩ := pigeon_round hm pw hq size
  have tree := pigeon_instance pw hq sm big len hr
  have lower : 1 ≤ q^12 := pos_iff_one_le.mp tree.budget.pm
  have h := tree.bound cf (lo.trans (le_mul_of_one_le_left (Arithmetic.zero_le _) lower))
    (Arithmetic.mul_le_mul_left (less.le.trans lo))
  have cost := h.trans (add_le_add_right (compression_error big len cap) _)
  have one := pos_iff_one_le.mp hq.range_pos
  apply compression_precision less.le (rate.trans (show q ≤ q^5 by
    simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 5)))
  apply (mul_le_mul_iff_right₀ (pow_pos hq.range_pos 15)).mp
  rw [mul_add,← mul_assoc,← mul_assoc,← pow_add]
  exact cost

theorem no_nine_into_eight (hx : 0 < x) (cf : Compression (9*x) (8*x) f) : False := by
  have h := weak_pigeonhole cf (standard_brief 9)
  rw [Nat.cast_ofNat] at h
  have bad : (9+1)*(8*x) < 9*(9*x) := calc
    _ < (9+1)*(8*x)+x := lt_add_of_pos_right _ hx
    _ = _ := by grind only
  exact bad.not_ge h

end FFL.FirstOrder.Arithmetic.BoundedPrimes
