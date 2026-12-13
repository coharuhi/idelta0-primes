import BoundedPrimes.FirstPredictor

/-! Use the common denominator in (2) to transfer an approximate root gap.
The condition 4tWη ≤ D leaves half the original discrepancy. No rounding. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {D S M t w W η : V} {p q r f g m : V → V}

lemma times_average (h : AverageTree S η p) (L : V) :
    AverageTree S (L*η) (fun z => L*p z) := by
  constructor
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := L) (h.1 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := L) (h.2 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le

theorem doubled_gap {x y : V} (budget : t*(2*((2*W)*η)) ≤ D)
    (gap : y + 2*D < x) :
    2*y + 2*(D + t*(2*((2*W)*η))) < 2*x := by
  rw [← mul_add]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  apply lt_of_le_of_lt _ gap
  rw [two_mul D]
  exact add_le_add_right (add_le_add_right budget _) _

theorem approximate_root (budget : t*(2*((2*W)*η)) ≤ D)
    (gap : Apart (2*D) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    Apart (2*(D + t*(2*((2*W)*η)))) (2*((2*W)*p 1)) ((2*W)*q 1 + (2*W)*r 1) := by
  rcases gap with h | h
  · exact Or.inl (by simpa only [mul_add, mul_assoc] using doubled_gap budget h)
  · exact Or.inr (by simpa only [mul_add, mul_assoc] using doubled_gap budget h)

def HalfGap (t S M : V) (m f g : V → V) (W : V) : Prop :=
  ∃ x < S, ∃ u v,
    Sums M (fun i => f (xorWord t S x (m i))) u ∧
    Sums M (fun i => g (xorWord t S x (m i))) v ∧ W*v + M < W*u

theorem cancel_approximate (ht : Exponential t S) (pd : 0 < D)
    (pf : ∀ i < S, p (S+i) = (2*D) * (W * f i))
    (qg : ∀ i < S, q (S+i) = (2*D) * (W * g i))
    (count : ∀ y < S, (∃ u, Sums M (fun j => f (xorWord t S y (m j))) u) ∧
                     (∃ v, Sums M (fun j => g (xorWord t S y (m j))) v))
    (gap : LeafGap t S M (2*D) m p q) : HalfGap t S M m f g W := by
  obtain ⟨y, hy, x, z, hx, hz, lt⟩ := gap
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := count y hy
  have e : x = (2*D) * (W*u) :=
    (hx.congr (g := fun j => (2*D) * (W * f (xorWord t S y (m j))))
      (fun j _ => pf _ (xor_bits ht hy (m j)).1)).unique ((hu.scale W).scale (2*D))
  have e' : z = (2*D) * (W*v) :=
    (hz.congr (g := fun j => (2*D) * (W * g (xorWord t S y (m j))))
      (fun j _ => qg _ (xor_bits ht hy (m j)).1)).unique ((hv.scale W).scale (2*D))
  refine ⟨y, hy, u, v, hu, hv, (mul_lt_mul_iff_right₀ (mul_pos zero_lt_two pd)).mp ?_⟩
  rw [e, e', mul_comm M (2*D)] at lt
  rwa [mul_add]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
