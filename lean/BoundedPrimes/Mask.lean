import BoundedPrimes.Forest

/-!
The property of XOR used by (2) is that each mask fixes the root and
either preserves or exchanges the two children of each internal node.
Separate that property from the argument about arithmetic averages.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {t B e d X n : V} {p q r s : V → V} {σ : V → V → V}

/-- One transformation on node indices, extended to the dummy node zero. -/
structure TreeMask (B : V) (M : V → V) : Prop where
  root : M 1 = 1
  within : ∀ z < 2*B, M z < 2*B
  inner : ∀ z, 0 < z → z < B → 0 < M z ∧ M z < B
  branch : ∀ z, 0 < z → z < B →
    (M (2*z) = 2*M z ∧ M (2*z+1) = 2*M z + 1) ∨
    (M (2*z) = 2*M z + 1 ∧ M (2*z+1) = 2*M z)

theorem GapTree.mask {M : V → V} (h : GapTree B e p q) (m : TreeMask B M) :
    GapTree B e (fun z => p (M z)) (fun z => q (M z)) := by
  intro z hz lz
  obtain ⟨hl, hr⟩ := m.inner z hz lz
  have step := h (M z) hl hr
  dsimp only
  rcases m.branch z hz lz with ⟨l, r'⟩ | ⟨l, r'⟩
  · rwa [l, r']
  · rw [l, r', add_comm (q (2*M z+1)), add_comm (p (2*M z+1))]
    exact step

theorem GapTree.add {e' : V} (h : GapTree B e p q) (k : GapTree B e' r s) :
    GapTree B (e + e') (fun z => p z + r z) (fun z => q z + s z) := by
  intro z hz lz
  have g := h z hz lz
  have f := k z hz lz
  have total := (add_le_add_left g _).trans (add_le_add_right f _)
  simpa only [mul_add, add_assoc, add_comm, add_left_comm] using total

/-- Twice the signed combination in §2, so the numerator error is 4e.
For the opposite sign interchange the two sides. -/
theorem combination (hp : AverageTree B e p) (hq : AverageTree B e q)
    (hr : AverageTree B e r) :
    GapTree B ((e+e)+(e+e)) (fun z => 2*p z) (fun z => q z + r z) ∧
    GapTree B ((e+e)+(e+e)) (fun z => q z + r z) (fun z => 2*p z) := by
  constructor
  · simpa only [two_mul, add_zero, zero_add] using
      (hp.1.add hp.1).add (hq.2.add hr.2)
  · simpa only [two_mul, add_zero, zero_add] using
      (hq.1.add hr.1).add (hp.2.add hp.2)

/-- Equation (2), stated for one sign on a common scale. The opposite sign
uses the same theorem with p and q exchanged. Only the masks are summed. -/
theorem masked_leaf [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p]
    [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q] [Bounded₂ σ] [𝚺ᴬ₀.DefinableFunction₂ σ]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n)
    (sp : ∀ z < 2*B, p z < X ^ (c + 1)) (sq : ∀ z < 2*B, q z < X ^ (c + 1))
    (ms : ∀ j < n, TreeMask B (fun z => σ z j)) (tree : GapTree B e p q)
    (gap : q 1 + (d + t*e) < p 1) :
    ∃ z, B ≤ z ∧ z < 2*B ∧ ∃ x y,
      Sums n (fun j => p (σ z j)) x ∧ Sums n (fun j => q (σ z j)) y ∧ y + n*d < x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : DefinableBoundedFunction₂ (fun z j => p (σ z j)) := by definability
  have dq : DefinableBoundedFunction₂ (fun z j => q (σ z j)) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  exact forest_leaf (P := fun z j => p (σ z j)) (Q := fun z j => q (σ z j))
    pow pos big len nz (fun z hz j hj => sp _ ((ms j hj).within z hz))
    (fun z hz j hj => sq _ ((ms j hj).within z hz))
    (fun j hj => tree.mask (ms j hj))
    (fun j hj => by rw [show σ 1 j = 1 from (ms j hj).root]; simp) gap

end FFL.FirstOrder.Arithmetic.BoundedPrimes
