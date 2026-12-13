import BoundedPrimes.Rectangle

/-!
Reindex along a definable graph on two short intervals, by summing
the same matrix along rows and along columns. Neither interval is
assumed to be an externally finite Lean type.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {X m n u v k : V} {f g : V → V}

/-- A single nonzero entry, possibly of weight zero. -/
theorem sum_single (hk : k < n) (hz : ∀ i < n, i ≠ k → f i = 0) :
    Sums n f (f k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i => if k < i then f k else 0
  have bd : Bounded₁ R := by
    refine ⟨&(f k), ?_⟩
    intro w
    by_cases h : k < w 0
    · simp [R, h]
    · simp [R, h]
  have df : 𝚺ᴬ₀.DefinableFunction₁ R := by
    have d : 𝚺ᴬ₀.DefinableRel (fun y i => (k < i ∧ y = f k) ∨ (¬k < i ∧ y = 0)) := by
      definability
    apply d.of_iff
    intro w
    by_cases h : k < w 1 <;> simp [R, h]
  refine ⟨R, ⟨bd, df, by simp [R], ?_⟩, by simp [R, hk]⟩
  intro i hi
  rcases lt_trichotomy i k with lt | rfl | gt
  · simp [R, hz i hi lt.ne, lt_succ_iff_le, lt.not_ge, lt.not_gt]
  · simp [R]
  · simp [R, hz i hi gt.ne', gt, lt_succ_iff_le, gt.le]

open Classical in
noncomputable def masked (P : V → V → Prop) (f : V → V) (i j : V) : V :=
  if P i j then f i else 0

variable {P : V → V → Prop} [𝚺ᴬ₀.DefinableRel P]
variable [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]

instance masked_bounded : Bounded₂ (masked P f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (fun i (_ : V) => f i) := by definability
  obtain ⟨t, ht⟩ := d.1
  refine ⟨t, ?_⟩
  intro w
  apply le_trans _ (ht w)
  by_cases h : P (w 0) (w 1) <;> simp [masked, h]

instance masked_definable : 𝚺ᴬ₀.DefinableFunction₂ (masked P f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₃
      (fun y i j => (P i j ∧ y = f i) ∨ (¬ P i j ∧ y = 0)) := by definability
  apply d.of_iff
  intro w
  by_cases h : P (w 1) (w 2) <;> simp [masked, h]

/-- Sum over the columns of the graph of a short map, allowing nontrivial fibers. -/
theorem sum_fibers (s : Sums m f u) (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a) (small : ∀ i < m, f i < X ^ (c + 1))
    (rows : ∀ i < m, ∃! j, j < n ∧ P i j) :
    DoubleSum n m (fun j i => masked P f i j) u := by
  have h : DoubleSum m n (masked P f) u := by
    refine ⟨f, ?_, s⟩
    intro i hi
    obtain ⟨j, ⟨hj, hp⟩, hu⟩ := rows i hi
    have r := sum_single (f := masked P f i) hj (fun l hl ne => by
      have z : ¬P i l := fun e => ne (hu l ⟨hl, e⟩)
      simp [masked, z])
    rwa [show masked P f i j = f i by simp [masked, hp]] at r
  apply h.swap pos big hm hn
  intro i hi j _
  by_cases e : P i j
  · simpa [masked, e] using small i hi
  · simpa [masked, e] using (pow_pos pos (c + 1))

theorem sum_reindex (s : Sums m f u) (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a) (small : ∀ i < m, f i < X ^ (c + 1))
    (rows : ∀ i < m, ∃! j, j < n ∧ P i j)
    (cols : ∀ j < n, ∃! i, i < m ∧ P i j)
    (matchval : ∀ i < m, ∀ j < n, P i j → f i = g j) :
    Sums n g u := by
  obtain ⟨r, hr, sr⟩ := sum_fibers s pos big hm hn small rows
  apply sr.congr
  intro j hj
  obtain ⟨i, ⟨hi, hp⟩, hu⟩ := cols j hj
  have single := sum_single (f := fun l => masked P f l j) hi (fun l hl ne => by
    have z : ¬P l j := fun e => ne (hu l ⟨hl, e⟩)
    simp [masked, z])
  exact ((hr j hj).unique single).trans (by simp [masked, hp, matchval _ hi _ hj hp])

end FFL.FirstOrder.Arithmetic.BoundedPrimes
