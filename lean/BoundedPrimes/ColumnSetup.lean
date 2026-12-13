import BoundedPrimes.ColumnSizes

/-! Choose a field and all storage bounds for degree and time bounded by any available binary length. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}


variable {S h m q r d : V} {F : WordField p}

structure ColumnRoom (n p w K h S r m : V) : Prop extends ColumnSpace p w K h S where
  length : n < w*(h+1)
  positive : 0 < r
  steps : n ≤ r^2
  record : Exponential ((w*w+w*w)*r) m

theorem column_setup (hn : Exponential n N) :
    ∃ p w K h S r m, ColumnRoom n p w K h S r m ∧ Nonempty (WordField p) := by
  let Y := 2*N + ((2^fieldThreshold 1 : ℕ) : V)
  have size := (standard_power (V := V) (fieldThreshold 1)).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold 1 : ℕ) : V) ≤ Y from le_add_self))
  have top : n+1 ≤ log Y := hn.succ.log_eq_of_exp.ge.trans
    (log_monotone (show 2*N ≤ Y from le_self_add))
  obtain ⟨w,p,pw,_,bound,hp,low,short,f⟩ := decoder_field 1 le_rfl size
  have large : 2 ≤ log Y := (le_self_add.trans
    (show (2 : V)+((2^fieldFloor 1 : ℕ) : V) ≤ log Y by
      simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using size))
  have lb : log Y ≤ p := by simpa only [pow_one] using low
  have b : w ≤ 2*ceilingLog (log Y) := by simpa only [Nat.mul_one,Nat.cast_ofNat] using bound
  obtain ⟨S,r,m,hS,pos,len,rec⟩ := column_blocks size b pw.pos
  have fit : w*(n/w+1) ≤ n+w := by rw [mul_add,mul_one]; exact add_le_add_left (mul_div_le _ _) _
  obtain ⟨K,⟨_,hk⟩,_⟩ := power_initial_segment (hn.add_mul hp) fit
  exact ⟨p,w,K,n/w,S,r,m,⟨⟨⟨hp,hk⟩,pw.pos,hS,brief_of_bound short,
    (div_le n w).trans_lt ((succ_le_iff_lt.mp top).trans_le lb),
    one_lt_two.trans_le (large.trans lb)⟩,lt_mul_div _ pw.pos,pos,
    (succ_le_iff_lt.mp top).le.trans len,rec⟩,f⟩

theorem ColumnRoom.iterate (R : ColumnRoom n p w K h S r m)
    {T : V → V → V → Prop} (d : 𝚺ᴬ₀.DefinableRel₃ T) (t : Transition T (S*S)) :
    Iteration T (S*S) (r^2) (iterGraph T (w*w+w*w) (S*S) m r 1) :=
  short_iteration t R.positive (R.state.add_mul R.state) R.record 1

end FFL.FirstOrder.Arithmetic.BoundedPrimes
