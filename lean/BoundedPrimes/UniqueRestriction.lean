import BoundedPrimes.FailureUnion
import BoundedPrimes.RateArithmetic

/-! The root bound makes the true restriction unique even when the degree is nonstandard. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

lemma point_power : Exponential (w*32) (p^32) := by
  simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32

lemma sample_brief : Brief (p^32*p^32) := by
  rw [← pow_add]
  exact brief_of_bound S.sample_short.2

lemma tail_brief : Brief (p-1) := (brief_of_bound S.field_short).mono (sub_le_self p 1)

lemma degree_lt_field : curveDegree s < p := by
  exact S.degree_small.trans_le (le_trans (by
    simpa using pow_le_pow_right₀ S.high.le
      (show 1 ≤ fieldExponent d by unfold fieldExponent; omega)) S.lower)

theorem restriction_unique {f : V → V} (small : ∀ x < p^32, f x < p)
    (ha : a < K) (hb : b < K)
    (ra : F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a)
    (rb : F.Restriction f w 32 (p^32) K (curveDegree s+1) y q b) : a = b := by
  by_contra ne
  obtain ⟨r,hr,count⟩ := S.agreement F ha hb ne
  have eq : r = p*1 := Sums.unique count ((sum_constant p 1).congr (by
    intro t ht
    obtain ⟨x,hx,cx,va⟩ := ra t ht
    obtain ⟨z,hz,cz,vb⟩ := rb t ht
    have := (F.curve_value S.alphabet S.point_power ht y (q%(p^32)) (q/(p^32))).unique
      ⟨hz,cz⟩ ⟨hx,cx⟩
    subst z
    have e : F.Common w K (curveDegree s+1) a b t := ⟨_,small _ hx,va,vb⟩
    simp [truthBit,e]))
  rw [mul_one] at eq
  exact (hr.trans_lt S.degree_lt_field).ne eq

end DecoderScale

end FFL.FirstOrder.Arithmetic.BoundedPrimes
