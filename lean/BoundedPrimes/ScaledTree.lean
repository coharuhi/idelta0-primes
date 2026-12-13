import BoundedPrimes.Hybrids

/-!
Preserve a rational threshold in the exact first pass. Multiplying the
three tree numerators by W tests error 1/W by integer arithmetic.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {S X W t w M : V} {p q r : V → V}

lemma times_exact (h : AverageTree S 0 p) (W : V) :
    AverageTree S 0 (fun z => W * p z) := by
  constructor
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := W) (h.1 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := W) (h.2 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le

def LocalGap (t S M : V) (m p q : V → V) (W : V) : Prop :=
  ∃ y < S, ∃ u v,
    Sums M (fun j => p (xorWord t S y (m j))) u ∧
    Sums M (fun j => q (xorWord t S y (m j))) v ∧ W*v + 2*M < W*u

/-- Cancel the leaf scale S from the discrepancy obtained by (2). -/
theorem cancel_leaves {f g m : V → V}
    (ht : Exponential t S)
    (pf : ∀ i < S, p (S+i) = S * (W * f i))
    (qg : ∀ i < S, q (S+i) = S * (W * g i))
    (count : ∀ y < S, (∃ u, Sums M (fun j => f (xorWord t S y (m j))) u) ∧
                     (∃ v, Sums M (fun j => g (xorWord t S y (m j))) v))
    (gap : LeafGap t S M (2*S) m p q) : LocalGap t S M m f g W := by
  obtain ⟨y, hy, x, z, hx, hz, lt⟩ := gap
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := count y hy
  have e : x = S * (W*u) :=
    (hx.congr (g := fun j => S * (W * f (xorWord t S y (m j))))
      (fun j _ => pf _ (xor_bits ht hy (m j)).1)).unique ((hu.scale W).scale S)
  have e' : z = S * (W*v) :=
    (hz.congr (g := fun j => S * (W * g (xorWord t S y (m j))))
      (fun j _ => qg _ (xor_bits ht hy (m j)).1)).unique ((hv.scale W).scale S)
  refine ⟨y, hy, u, v, hu, hv, (mul_lt_mul_iff_right₀ ht.range_pos).mp ?_⟩
  rw [e, e'] at lt
  simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using lt

/-- Both sample spaces can be short even though a uniform prefix of
every test cannot be stored. -/
theorem scaled_discrepancy [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    (m : V → V) [Bounded₁ m] [𝚺ᴬ₀.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (le : M ≤ S)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (short : S ≤ (log X)^a) (scale : W ≤ X)
    (b : ∀ z, 0 < z → z < 2*S → p z ≤ S ∧ q z ≤ S ∧ r z ≤ S)
    (hp : AverageTree S 0 p) (hq : AverageTree S 0 q) (hr : AverageTree S 0 r)
    (gap : Apart (2*S) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    LeafGap t S M (2*S) m (fun z => 2*(W*p z)) (fun z => W*q z + W*r z) ∨
    LeafGap t S M (2*S) m (fun z => W*q z + W*r z) (fun z => 2*(W*p z)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : DefinableBoundedFunction₁ (fun z => W*p z) := by definability
  have dq : DefinableBoundedFunction₁ (fun z => W*q z) := by definability
  have dr : DefinableBoundedFunction₁ (fun z => W*r z) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have := dr.1
  have := dr.2
  have h2 : 2 ≤ X := by simpa only [one_add_one_eq_two] using succ_le_iff_lt.mpr room.large
  have bound : 2*(W*S) < X^(2+1 : ℕ) := by
    have hS := short_lt room.pos room.cutoff_le short
    rw [← mul_assoc, pow_succ, sq]
    exact lt_of_le_of_lt (Arithmetic.mul_le_mul_right
      ((Arithmetic.mul_le_mul_right h2).trans (Arithmetic.mul_le_mul_left scale)))
      (mul_lt_mul_of_pos_left hS (mul_pos room.pos room.pos))
  apply xor_discrepancy (p := fun z => W*p z) (q := fun z => W*q z) (r := fun z => W*r z)
    m ht room.pos big (le.trans short) hm.range_pos bound _ (times_exact hp W)
    (times_exact hq W) (times_exact hr W)
  · simpa using gap
  · intro z hz lz
    obtain ⟨l, h, k⟩ := b z hz lz
    exact ⟨Arithmetic.mul_le_mul_left l, Arithmetic.mul_le_mul_left h, Arithmetic.mul_le_mul_left k⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
