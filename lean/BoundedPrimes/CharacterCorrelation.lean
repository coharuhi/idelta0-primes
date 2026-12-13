import BoundedPrimes.DecoderBounds
import BoundedPrimes.PolynomialCharacter

/-! Pairwise correlation from §5.2 in the model. If u signs match out of
(p−1)p pairs, the inner product before normalization is 2u−(p−1)p. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K n a b X s : V} {d C : ℕ}

theorem WordField.character_correlation (F : WordField p)
    (hp : Exponential w p) (hK : Exponential (w*(n+1)) K)
    (room : CountRoom X d) (short : p ≤ (log X)^d) (hn : n ≤ (log X)^d)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ n, CountOf (p-1) (fun t => F.Common w K (n+1) a b (1+t)) r ∧
      ∃ u, DoubleSum (p-1) p
        (fun t v => truthBit (F.SameChar w K (n+1) a b (1+t) v)) u ∧
        2*u = (p-1)*p+p*r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dP : 𝚺ᴬ₀.DefinablePred (fun t => F.Common w K (n+1) a b t) := by definability
  obtain ⟨k, hk, count⟩ := F.polynomial_agreement hp hK room short hn ha hb ne
  obtain ⟨r, hr, tail⟩ := count_tail (P := fun t => F.Common w K (n+1) a b t)
    room short F.closed.size.le count
  have outer := (sum_constant (p-1) (p/2)).add (Sums.scale tail (p/2))
  refine ⟨r, hr.trans hk, tail, _, ⟨_, ?_, outer⟩, ?_⟩
  · intro t ht
    have lim : 1+t < p := by
      rw [add_comm]
      exact lt_of_lt_of_eq (add_lt_add_left ht 1) (sub_add_self_of_le F.closed.size.le)
    exact F.character_row hp hK room short lim a b
  · rw [mul_add, mul_left_comm, ← mul_assoc 2 (p/2) r, F.pow.two_mul_div_two F.closed.size.ne']

theorem DecoderScale.correlation (S : DecoderScale X C d s w p K) (F : WordField p)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ u, DoubleSum (p-1) p
        (fun t v => truthBit (F.SameChar w K (curveDegree s+1) a b (1+t) v)) u ∧
        2*u ≤ (p-1)*p+p*curveDegree s := by
  obtain ⟨r, hr, _, u, su, eq⟩ :=
    F.character_correlation S.alphabet S.power S.room S.field_short S.degree_short ha hb ne
  exact ⟨u, su, eq.trans_le (add_le_add_right (Arithmetic.mul_le_mul_left hr) _)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
