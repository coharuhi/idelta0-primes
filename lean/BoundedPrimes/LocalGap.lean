import BoundedPrimes.ScaledTree

/-!
For exact seed trees, the signed root inequality passes to actual
indicator sums on one fixing with the same rational threshold.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {S X W t w M : V} {p q r : V → V} {F G H : V → Prop}

noncomputable def twiceBit (F : V → Prop) (i : V) : V := 2 * truthBit (F i)
noncomputable def pairBit (G H : V → Prop) (i : V) : V := truthBit (G i) + truthBit (H i)

def LocalDiscrepancy (t S M : V) (m : V → V) (F G H : V → Prop) (W : V) : Prop :=
  LocalGap t S M m (twiceBit F) (pairBit G H) W ∨
  LocalGap t S M m (pairBit G H) (twiceBit F) W

lemma masked_count (m : V → V) [Bounded₁ m] [𝚺ᴬ₀.DefinableFunction₁ m]
    (room : CountRoom X a) (short : M ≤ (log X)^a) (t S y : V)
    (F : V → Prop) [𝚺ᴬ₀.DefinablePred F] :
    ∃ u, Sums M (fun j => truthBit (F (xorWord t S y (m j)))) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun j => F (xorWord t S y (m j))
  have d : 𝚺ᴬ₀.DefinablePred P := by unfold P xorWord; definability
  exact (count_exists (P := P) room short).exists

theorem exact_local_gap [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    [𝚺ᴬ₀.DefinablePred F] [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H]
    (m : V → V) [Bounded₁ m] [𝚺ᴬ₀.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (le : M ≤ S)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (short : S ≤ (log X)^a) (scale : W ≤ X)
    (b : ∀ z, 0 < z → z < 2*S → p z ≤ S ∧ q z ≤ S ∧ r z ≤ S)
    (hp : AverageTree S 0 p) (hq : AverageTree S 0 q) (hr : AverageTree S 0 r)
    (fp : ∀ i < S, p (S+i) = S * truthBit (F i))
    (gq : ∀ i < S, q (S+i) = S * truthBit (G i))
    (hr' : ∀ i < S, r (S+i) = S * truthBit (H i))
    (gap : Apart (2*S) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    LocalDiscrepancy t S M m F G H W := by
  have f (i : V) (hi : i < S) : 2*(W*p (S+i)) = S * (W * twiceBit F i) := by
    rw [fp i hi, twiceBit]
    ac_rfl
  have g (i : V) (hi : i < S) :
      W*q (S+i) + W*r (S+i) = S * (W * pairBit G H i) := by
    rw [gq i hi, hr' i hi, pairBit, ← mul_add, ← mul_add, mul_left_comm]
  have sums (y : V) (_ : y < S) :
      (∃ u, Sums M (fun j => twiceBit F (xorWord t S y (m j))) u) ∧
      (∃ v, Sums M (fun j => pairBit G H (xorWord t S y (m j))) v) := by
    obtain ⟨_, sf⟩ := masked_count m room (le.trans short) t S y F
    obtain ⟨_, sg⟩ := masked_count m room (le.trans short) t S y G
    obtain ⟨_, sh⟩ := masked_count m room (le.trans short) t S y H
    exact ⟨⟨_, sf.scale 2⟩, ⟨_, sg.add sh⟩⟩
  rcases scaled_discrepancy m ht hm le room big short scale b hp hq hr gap with pos | neg
  · exact Or.inl (cancel_leaves ht f g sums pos)
  · exact Or.inr (cancel_leaves ht g f (fun y hy => (sums y hy).symm) neg)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
