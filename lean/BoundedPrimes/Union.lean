import BoundedPrimes.Reindex

/-!
The finite union bound for short tables and a witness outside all bad events.
The same calculations only give a pigeonhole result on short intervals.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {X m n u v : V} {g : V → V} {f : V → V → V}

theorem Running.mono {r : V → V} (h : Running n g r) {i j : V} (hij : i ≤ j) (hj : j ≤ n) :
    r i ≤ r j := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  suffices ∀ k ≤ n, i ≤ k → r i ≤ r k from this j hj hij
  intro k
  induction k using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ hi
    rw [le_antisymm hi (Arithmetic.zero_le i)]
  case succ k ih =>
    intro hk hi
    rcases hi.eq_or_lt with eq | lt
    · rw [eq]
    · have hkn := succ_le_iff_lt.mp hk
      rw [h.next k hkn]
      exact (ih hkn.le (lt_succ_iff_le.mp lt)).trans le_self_add

theorem Sums.entry_le (s : Sums n g v) {j : V} (hj : j < n) : g j ≤ v := by
  obtain ⟨r, hr, rfl⟩ := s
  apply le_trans _ (hr.mono (succ_le_iff_lt.mpr hj) le_rfl)
  rw [hr.next j hj]
  exact le_add_self

/-- If every point of weight g(j) is covered by one row of at least that
weight, the sum of all row weights bounds the total weight. -/
theorem sum_union [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]
    (s : DoubleSum m n f u) (t : Sums n g v)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1))
    (cover : ∀ j < n, ∃ i < m, g j ≤ f i j) :
    v ≤ u := by
  obtain ⟨_, cols, total⟩ := s.swap pos big hm hn small
  apply t.mono total
  intro j hj
  obtain ⟨i, hi, hit⟩ := cover j hj
  exact hit.trans ((cols j hj).entry_le hi)

/-- A family of short rows of total mass less than the number of columns
has a common zero column. There is no assumption of independence. -/
theorem avoid [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]
    (s : DoubleSum m n f u)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) (low : u < n) :
    ∃ j < n, ∀ i < m, f i j = 0 := by
  by_contra! h
  have cover (j : V) (hj : j < n) : ∃ i < m, 1 ≤ f i j := by
    obtain ⟨i, hi, ne⟩ := h j hj
    have lt := lt_of_le_of_ne (Arithmetic.zero_le _) (Ne.symm ne)
    exact ⟨i, hi, by simpa using succ_le_iff_lt.mpr lt⟩
  have b := sum_union s (sum_constant n 1) pos big hm hn small cover
  exact low.not_ge (by simpa using b)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
