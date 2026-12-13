import BoundedPrimes.Xor

/-!
Equation (2) for the actual XOR operation. All inequalities are written
after clearing the common denominator. The mask words may repeat.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {t B e d X n : V} {p q r M : V → V}

def Apart (d x y : V) : Prop := y + d < x ∨ x + d < y

/-- XOR one fixed leaf with all the masks. The two sums record the positive
and negative parts of the signed expression, before division by n. -/
def LeafGap (t B n d : V) (M p q : V → V) : Prop :=
  ∃ y < B, ∃ u v,
    Sums n (fun j => p (B + xorWord t B y (M j))) u ∧
    Sums n (fun j => q (B + xorWord t B y (M j))) v ∧ v + n*d < u

theorem xor_leaf [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₁ M] [𝚺ᴬ₀.DefinableFunction₁ M]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n)
    (sp : ∀ z, 0 < z → z < 2*B → p z < X ^ (c + 1))
    (sq : ∀ z, 0 < z → z < 2*B → q z < X ^ (c + 1))
    (tree : GapTree B e p q) (gap : q 1 + (d + t*e) < p 1) :
    LeafGap t B n d M p q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let σ := fun z j => xorNode t z (M j)
  have ds : DefinableBoundedFunction₂ σ := by unfold σ xorNode; definability
  have := ds.1
  have := ds.2
  have dp : DefinableBoundedFunction₂ (fun z j => p (σ z j)) := by definability
  have dq : DefinableBoundedFunction₂ (fun z j => q (σ z j)) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have ms (j : V) : TreeMask B (fun z => σ z j) := xor_tree_mask pow (M j)
  have hz (z j : V) : 0 < σ z j := lt_of_lt_of_le (level_pow z).range_pos le_self_add
  obtain ⟨z, l, h, u, v, hu, hv, bound⟩ :=
    forest_leaf (P := fun z j => p (σ z j)) (Q := fun z j => q (σ z j))
      pow pos big len nz (fun z h j _ => sp _ (hz z j) ((ms j).within z h))
      (fun z h j _ => sq _ (hz z j) ((ms j).within z h))
      (fun j _ => tree.mask (ms j))
      (fun j _ => by rw [show σ 1 j = 1 from (ms j).root]; simp) gap
  have lt : z-B < B := (Arithmetic.tsub_lt_iff_left l).mpr (by rwa [← two_mul])
  have eq (j : V) : σ z j = B + xorWord t B (z-B) (M j) := by
    unfold σ xorNode xorWord
    rw [add_tsub_self_of_le l, level_eq pow.range_pow2 l h]
  exact ⟨z-B, lt, u, v, hu.congr (fun j _ => congrArg p (eq j)),
    hv.congr (fun j _ => congrArg q (eq j)), bound⟩

/-- The two signs of (2) for three trees on the same integral scale D.
The root discrepancy is tested at d + 2te, and the conclusion at d.
The factors of two clear the halves in the linear combination. -/
theorem xor_discrepancy {D : V} [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    (M : V → V) [Bounded₁ M] [𝚺ᴬ₀.DefinableFunction₁ M]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n) (room : 2*D < X^(c+1))
    (bounds : ∀ z, 0 < z → z < 2*B → p z ≤ D ∧ q z ≤ D ∧ r z ≤ D)
    (hp : AverageTree B e p) (hq : AverageTree B e q) (hr : AverageTree B e r)
    (gap : Apart (2*(d + t*(2*e))) (2*p 1) (q 1 + r 1)) :
    LeafGap t B n (2*d) M (fun z => 2*p z) (fun z => q z + r z) ∨
    LeafGap t B n (2*d) M (fun z => q z + r z) (fun z => 2*p z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : DefinableBoundedFunction₁ (fun z => 2*p z) := by definability
  have dq : DefinableBoundedFunction₁ (fun z => q z + r z) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have left (z : V) (hz : 0 < z) (lt : z < 2*B) : 2*p z < X^(c+1) :=
    lt_of_le_of_lt (Arithmetic.mul_le_mul_left (bounds z hz lt).1) room
  have right (z : V) (hz : 0 < z) (lt : z < 2*B) : q z + r z < X^(c+1) := by
    obtain ⟨_, l, h⟩ := bounds z hz lt
    apply lt_of_le_of_lt _ room
    rw [two_mul]
    exact (add_le_add_left l _).trans (add_le_add_right h _)
  have scale : 2*(d+t*(2*e)) = 2*d + t*((e+e)+(e+e)) := by
    rw [mul_add, mul_left_comm 2 t, two_mul (2*e), two_mul e]
  rw [scale] at gap
  obtain ⟨hpos, hneg⟩ := combination hp hq hr
  rcases gap with g | g
  · exact Or.inl (xor_leaf pow pos big len nz left right hpos g)
  · exact Or.inr (xor_leaf pow pos big len nz right left hneg g)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
