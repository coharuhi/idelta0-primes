import BoundedPrimes.Subcube

/-!
Count indicators over short intervals. The image lemma counts an image
using its graph and never quantifies over an internal function space.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

structure CountRoom (X : V) (a : ℕ) : Prop where
  large : 1 < X
  cutoff_le : (cutoff a 1 : V) ≤ log X

open Classical in
noncomputable def truthBit (P : Prop) : V := if P then 1 else 0

def CountOf (n : V) (P : V → Prop) (u : V) : Prop :=
  Sums n (fun j => truthBit (P j)) u

variable {X m n u v : V} {a : ℕ} {P : V → Prop} {G : V → V → Prop}

lemma CountRoom.pos (h : CountRoom X a) : 0 < X := zero_lt_one.trans h.large

lemma CountRoom.bit (h : CountRoom X a) (P : Prop) : (truthBit P : V) < X ^ (0 + 1 : ℕ) := by
  by_cases e : P
  · simpa [truthBit, e] using h.large
  · simpa [truthBit, e] using h.pos

lemma bit_defined (P : V → Prop) [𝚺ᴬ₀.DefinablePred P] :
    DefinableBoundedFunction₁ (fun i => (truthBit (P i) : V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have b : Bounded₁ (fun i => (truthBit (P i) : V)) := by
    refine ⟨&(1 : V), ?_⟩
    intro w
    by_cases h : P (w 0) <;> simp [truthBit, h]
  have d : 𝚺ᴬ₀.DefinableRel (fun y i => (P i ∧ y = 1) ∨ (¬P i ∧ y = 0)) := by
    definability
  refine ⟨b, d.of_iff ?_⟩
  intro w
  by_cases h : P (w 1) <;> simp [truthBit, h]

lemma count_exists [𝚺ᴬ₀.DefinablePred P] (h : CountRoom X a) (hn : n ≤ (log X)^a) :
    ∃! y, CountOf n P y := by
  have := (bit_defined P).1
  have := (bit_defined P).2
  exact sum_exists h.pos (cutoff_step (c := 0) h.cutoff_le) hn (fun i _ => h.bit (P i))

lemma CountOf.unique (h : CountOf n P u) (k : CountOf n P v) : u = v :=
  Sums.unique h k

lemma count_none (h : ∀ i < n, ¬P i) : CountOf n P 0 :=
  (sum_zero n).congr (fun i hi => by simp [truthBit, h i hi])

/-- Count a definable bijection from an entire short interval
onto a specified subset of another short interval. -/
theorem count_image [𝚺ᴬ₀.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (rows : ∀ i < m, ∃! j, j < n ∧ G i j)
    (into : ∀ i < m, ∀ j < n, G i j → P j)
    (onto : ∀ j < n, P j → ∃! i, i < m ∧ G i j) :
    CountOf n P m := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₁ (fun _ : V => (1 : V)) := by definability
  have := d.1
  have := d.2
  have one : Sums m (fun _ => 1) m := by simpa using sum_constant m 1
  obtain ⟨r, hr, sr⟩ := sum_fibers one h.pos (c := 0) h.cutoff_le hm hn
    (fun _ _ => by simpa using h.large) rows
  apply sr.congr
  intro j hj
  by_cases e : P j
  · obtain ⟨i, ⟨hi, hit⟩, un⟩ := onto j hj e
    have single := sum_single (f := fun l => masked G (fun _ => 1) l j) hi (fun l hl ne => by
      have z : ¬G l j := fun b => ne (un l ⟨hl, b⟩)
      simp [masked, z])
    exact ((hr j hj).unique single).trans (by simp [masked, hit, truthBit, e])
  · have z (i : V) (hi : i < m) : ¬G i j := fun b => e (into i hi j hj b)
    have non := (sum_zero m).congr (g := fun i => masked G (fun _ => 1) i j)
      (fun i hi => by simp [masked, z i hi])
    exact ((hr j hj).unique non).trans (by simp [truthBit, e])

theorem subcube_count {t B w N x : V} {s : V → V} [Bounded₁ s] [𝚺ᴬ₀.DefinableFunction₁ s]
    (h : CountRoom X a) (ht : Exponential t B) (hw : Exponential w N)
    (hs : Positions s w t) (hx : x < B) (short : B ≤ (log X)^a) (small : N ≤ (log X)^a) :
    CountOf B (Outside s w t x) N := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun j y => xorWord t B x (interleave ht w s j) = y
  have d : 𝚺ᴬ₀.DefinableRel G := by unfold G xorWord; definability
  obtain ⟨go, back⟩ := subcube_bijection ht hw hs hx
  apply count_image (G := G) h small short _ _ back
  · intro j hj
    exact ⟨_, ⟨(go j hj).1, rfl⟩, fun _ e => e.2.symm⟩
  · rintro j hj _ _ rfl
    exact (go j hj).2

end FFL.FirstOrder.Arithmetic.BoundedPrimes
