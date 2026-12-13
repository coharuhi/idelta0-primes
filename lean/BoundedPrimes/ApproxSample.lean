import BoundedPrimes.ErrorBudget

/-! Localize an approximate seed estimate even when the seed space is long.
Only the restriction space of size M and the mask sums need to be short. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {X D S M t w W η : V} {p q r : V → V} {F G H : V → Prop}

structure SeedRow (S D η : V) (F : V → Prop) (p : V → V) : Prop where
  bound : ∀ z, 0 < z → z < 2*S → p z ≤ D
  leaf : ∀ i < S, p (S+i) = D * truthBit (F i)
  tree : AverageTree S η p

theorem approximate_local [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    [𝚺ᴬ₀.DefinablePred F] [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H]
    (m : V → V) [Bounded₁ m] [𝚺ᴬ₀.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (pd : 0 < D)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (short : M ≤ (log X)^a) (space : 2*((2*W)*D) < X^(c+1))
    (budget : t*(2*((2*W)*η)) ≤ D)
    (hp : SeedRow S D η F p) (hq : SeedRow S D η G q) (hr : SeedRow S D η H r)
    (gap : Apart (2*D) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    HalfGap t S M m (twiceBit F) (pairBit G H) W ∨
    HalfGap t S M m (pairBit G H) (twiceBit F) W := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : DefinableBoundedFunction₁ (fun z => (2*W)*p z) := by definability
  have dq : DefinableBoundedFunction₁ (fun z => (2*W)*q z) := by definability
  have dr : DefinableBoundedFunction₁ (fun z => (2*W)*r z) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have := dr.1
  have := dr.2
  have f (i : V) (hi : i < S) : 2*((2*W)*p (S+i)) = (2*D) * (W * twiceBit F i) := by
    rw [hp.leaf i hi, twiceBit]
    ac_rfl
  have g (i : V) (hi : i < S) :
      (2*W)*q (S+i) + (2*W)*r (S+i) = (2*D) * (W * pairBit G H i) := by
    rw [hq.leaf i hi, hr.leaf i hi, pairBit, ← mul_add, ← mul_add]
    ac_rfl
  have sums (y : V) (_ : y < S) :
      (∃ u, Sums M (fun j => twiceBit F (xorWord t S y (m j))) u) ∧
      (∃ v, Sums M (fun j => pairBit G H (xorWord t S y (m j))) v) := by
    obtain ⟨_, sf⟩ := masked_count m room short t S y F
    obtain ⟨_, sg⟩ := masked_count m room short t S y G
    obtain ⟨_, sh⟩ := masked_count m room short t S y H
    exact ⟨⟨_, sf.scale 2⟩, ⟨_, sg.add sh⟩⟩
  have res := xor_discrepancy m ht room.pos big short hm.range_pos space
    (fun z hz lz => ⟨Arithmetic.mul_le_mul_left (hp.bound z hz lz),
      Arithmetic.mul_le_mul_left (hq.bound z hz lz), Arithmetic.mul_le_mul_left (hr.bound z hz lz)⟩)
    (times_average hp.tree (2*W)) (times_average hq.tree (2*W)) (times_average hr.tree (2*W))
    (approximate_root budget gap)
  rcases res with pos | neg
  · exact Or.inl (cancel_approximate ht pd f g sums pos)
  · exact Or.inr (cancel_approximate ht pd g f (fun y hy => (sums y hy).symm) neg)

variable {s : V → V → V} {P A : V → Prop} {n N j y l h e : V}

theorem approximate_sample [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (d : Design n w t e s) (hj : j < n)
    (ht : Exponential t S) (hm : Exponential w M) (pd : 0 < D)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (short : M ≤ (log X)^a) (space : 2*((2*W)*D) < X^(c+1))
    (budget : t*(2*((2*W)*η)) ≤ D)
    (hp : SeedRow S D η (SeedTest s P A n w N M (j+1) y) p)
    (hq : SeedRow S D η (SeedTest s P A n w N M j l) q)
    (hr : SeedRow S D η (SeedTest s P A n w N M j h) r)
    (gap : Apart (2*D) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    BadSlice s P A n w t N M S W 1 j y l h := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.bounded
  have := d.formula
  have ds : DefinableBoundedFunction₁ (fun i => s j i) := by definability
  have := ds.1
  have := ds.2
  let m := interleave ht w (s j)
  have slice (x : V) (hx : x < S) :
      Slice s w t S M j x (fun i => xorWord t S x (m i)) := by
    have df : DefinableBoundedFunction₁ (fun i => xorWord t S x (m i)) := by
      unfold xorWord
      definability
    have bij := subcube_bijection ht hm (d.positions j hj) hx
    exact ⟨df.1, df.2, bij.1, bij.2⟩
  have bad := approximate_local m ht hm pd room big short space budget hp hq hr gap
  rcases bad with ⟨x, hx, u, v, hu, hv, lt⟩ | ⟨x, hx, v, u, hv, hu, lt⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inl (by rwa [one_mul])⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inr (by rwa [one_mul])⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
