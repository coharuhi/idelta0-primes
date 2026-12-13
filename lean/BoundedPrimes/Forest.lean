import BoundedPrimes.Tree

/-!
Short families of signed averaging trees. The number of trees is short,
although the number of nodes of each tree need not be short.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {t B e d X n u v : V} {P Q : V → V → V} {p q : V → V}

theorem sum_gap (hp : ∀ z < 2*B, Sums n (P z) (p z))
    (hq : ∀ z < 2*B, Sums n (Q z) (q z))
    (trees : ∀ j < n, GapTree B e (fun z => P z j) (fun z => Q z j)) :
    GapTree B (n*e) p q := by
  intro z hz lt
  obtain ⟨_, ll, _, lr⟩ := children hz lt
  have lz := lt_of_lt_of_le lt le_two_mul_left
  have s := ((hp z lz).scale 2).add ((hq _ ll).add (hq _ lr))
  have r := (((hq z lz).scale 2).add ((hp _ ll).add (hp _ lr))).add ((sum_constant n e).scale 2)
  exact s.mono r (fun j hj => trees j hj z hz lt)

/-- A large discrepancy at the common root forces a short sum
discrepancy on a single leaf. All values are scaled by one denominator. -/
theorem forest_leaf [Bounded₂ P] [𝚺ᴬ₀.DefinableFunction₂ P]
    [Bounded₂ Q] [𝚺ᴬ₀.DefinableFunction₂ Q]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n)
    (sp : ∀ z < 2*B, ∀ j < n, P z j < X ^ (c + 1))
    (sq : ∀ z < 2*B, ∀ j < n, Q z j < X ^ (c + 1))
    (trees : ∀ j < n, GapTree B e (fun z => P z j) (fun z => Q z j))
    (roots : ∀ j < n, P 1 j = u ∧ Q 1 j = v)
    (gap : v + (d + t*e) < u) :
    ∃ z, B ≤ z ∧ z < 2*B ∧ ∃ x y, Sums n (P z) x ∧ Sums n (Q z) y ∧ y + n*d < x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨R, _, _, hR⟩ := uniform_sums pos big len sp
  obtain ⟨S, _, _, hS⟩ := uniform_sums pos big len sq
  have rp : DefinableBoundedFunction₁ (fun z => R z n) := by definability
  have rq : DefinableBoundedFunction₁ (fun z => S z n) := by definability
  have := rp.1
  have := rp.2
  have := rq.1
  have := rq.2
  have hp (z : V) (hz : z < 2*B) := (hR z hz).1.sums
  have hq (z : V) (hz : z < 2*B) := (hS z hz).1.sums
  have h := sum_gap (p := fun z => R z n) (q := fun z => S z n) hp hq trees
  by_contra no
  have leaves (z : V) (l : B ≤ z) (r : z < 2*B) : R z n ≤ S z n + n*d :=
    le_of_not_gt (fun gt => no ⟨z, l, r, _, _, hp z r, hq z r, gt⟩)
  have bound := h.root pow leaves
  have b := pos_iff_one_le.mp pow.range_pos
  have lt : 1 < 2*B := lt_of_lt_of_le one_lt_two (by simpa using b)
  have pu := ((hp 1 lt).congr (g := fun _ => u) (fun j hj => (roots j hj).1)).unique
    (sum_constant n u)
  have qv := ((hq 1 lt).congr (g := fun _ => v) (fun j hj => (roots j hj).2)).unique
    (sum_constant n v)
  apply gap.not_ge
  apply (mul_le_mul_iff_right₀ nz).mp
  rw [pu, qv] at bound
  simpa only [mul_add, mul_left_comm] using bound

end FFL.FirstOrder.Arithmetic.BoundedPrimes
