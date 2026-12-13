import BoundedPrimes.ProductTotal

/-! A total bounded-definable function reads the unique certified product,
with zero as the default. One function handles all intermediate widths. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q A L H p x y z : V}

def Answer (k Q A L z p x y : V) : Prop :=
  (x < p ∧ y < p ∧ z < p ∧ ProductAt k Q A L p x y z) ∨
  (¬(x < p ∧ y < p ∧ ∃ v < p, ProductAt k Q A L p x y v) ∧ z = 0)

lemma answer_unique (k Q A L p x y : V) : ∃! z, Answer k Q A L z p x y := by
  by_cases h : x < p ∧ y < p ∧ ∃ v < p, ProductAt k Q A L p x y v
  · obtain ⟨hx, hy, z, hz, ok⟩ := h
    refine ⟨_, Or.inl ⟨hx, hy, hz, ok⟩, ?_⟩
    rintro u (⟨_, _, hu, hit⟩ | ⟨no, _⟩)
    · exact product_unique k Q A L p _ hx _ hy _ hu _ hz hit ok
    · exact (no ⟨hx, hy, z, hz, ok⟩).elim
  · refine ⟨0, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro u (⟨hx, hy, hu, hit⟩ | ⟨_, eq⟩)
    · exact (h ⟨hx, hy, _, hu, hit⟩).elim
    · exact eq

noncomputable def fieldMul (k Q A L p x y : V) :=
  Classical.choose! (answer_unique k Q A L p x y)

lemma product_graph (k Q A L z p x y : V) :
    z = fieldMul k Q A L p x y ↔ Answer k Q A L z p x y :=
  Classical.choose!_eq_iff_right _

instance field_mul_bounded (k Q A L : V) : Bounded₃ (fieldMul k Q A L) := by
  refine ⟨#0, ?_⟩
  intro v
  rcases (product_graph k Q A L _ (v 0) (v 1) (v 2)).mp rfl with ⟨_, _, lt, _⟩ | ⟨_, eq⟩
  · exact lt.le
  · rw [eq]; exact Arithmetic.zero_le _

instance field_mul_defined (k Q A L : V) : 𝚺ᴬ₀.DefinableFunction₃ (fieldMul k Q A L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₄ (Answer k Q A L) := by unfold Answer; definability
  exact d.of_iff (fun _ => product_graph _ _ _ _ _ _ _ _)

lemma HasProducts.read (h : HasProducts k Q A L p) (hx : x < p) (hy : y < p) :
    fieldMul k Q A L p x y < p ∧ ProductAt k Q A L p x y (fieldMul k Q A L p x y) := by
  obtain ⟨z, l, hit⟩ := h x hx y hy
  rw [← (product_graph k Q A L z p x y).mpr (Or.inl ⟨hx, hy, l, hit⟩)]
  exact ⟨l, hit⟩

lemma product_base (h : HasProducts k Q A L 2) (hx : x < 2) (hy : y < 2) :
    fieldMul k Q A L 2 x y = x*y := by
  have f := (h.read hx hy).2
  rcases (rule_at _ _ _ _ _).mp (Certified.reason f product_positive)
    with ⟨_, e⟩ | ⟨q, _, hq, eq, _⟩
  · exact e
  · exact ((above_two hq).ne eq.symm).elim

noncomputable def quadProduct (M : V → V → V) (q x y : V) :=
  recombine q (M (x%q) (y%q)) (M (x%q) (y/q)) (M (x/q) (y%q))
    (M (x/q) (y/q)) (M (q/2) (M (x/q) (y/q)))

theorem product_step (h : HasProducts k Q A L (p*p)) (hp : 1 < p)
    (hx : x < p*p) (hy : y < p*p) :
    fieldMul k Q A L (p*p) x y = quadProduct (fieldMul k Q A L p) p x y := by
  have f := (h.read hx hy).2
  rcases (rule_at _ _ _ _ _).mp (Certified.reason f product_positive)
    with ⟨eq, _⟩ | ⟨q, _, _, eq, facts⟩
  · exact ((above_two hp).ne eq.symm).elim
  have same : q = p := le_antisymm (Arithmetic.sq_le_sq.mp (by rw [sq, sq, eq]))
    (Arithmetic.sq_le_sq.mp (by rw [sq, sq, eq]))
  subst q
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, i, j, l, m, o, last⟩ := facts
  have read {r s v : V} (hr : r < p) (hs : s < p) (hv : v < p)
      (hit : ProductAt k Q A L p r s v) : fieldMul k Q A L p r s = v :=
    ((product_graph _ _ _ _ _ _ _ _).mpr (Or.inl ⟨hr, hs, hv, hit⟩)).symm
  have pos := zero_lt_one.trans hp
  have xl := mod_lt x pos
  have yl := mod_lt y pos
  have xr : x/p < p := div_lt_of_lt_mul hx
  have yr : y/p < p := div_lt_of_lt_mul hy
  rw [last, quadProduct, read xl yl ha i, read xl yr hb j, read xr yl hc l, read xr yr hd m,
    read (half_below pos) hd he o]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
