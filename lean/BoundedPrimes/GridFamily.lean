import BoundedPrimes.ShiftCancellation

/-! One bounded graph for all trees of a family of grid tests. Pack the threshold and test number into a single high parameter. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {m : V} {u : V → V → V → V} {v : V → V → V}

lemma lift_pair_rows (du : DefinableBoundedFunction₂ v) :
    DefinableBoundedFunction₃ (fun t j y => v ⟪t,j⟫ y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

theorem Brief.threshold_rows (l : Brief b) (du : DefinableBoundedFunction₃ u) (W : V) :
    DefinableBoundedFunction₃ (fun t j y => total b (fun i => W*u (i+b*t) j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have dg : DefinableBoundedFunction₃ (fun z y i => W*u (i+b*π₁ z) (π₂ z) y) := by definability
  apply (lift_pair_rows (l.family₂ dg)).of_iff
  intro t
  exact congrArg (total b) (funext fun i => by simp)

def GridFamily (v : V → V → V) (m n N b D W : V) (u : V → V → V → V) : Prop :=
  DefinableBoundedFunction₃ u ∧ ∀ t < m,
    MeanTree n N (b*D) (fun y => W*D*v t y) (u t) ∧ SuffixOnly n N (u t) ∧
    ∀ j ≤ n, ∀ y < N, u t j y ≤ W*D*b

lemma reindex_rows (du : DefinableBoundedFunction₃ u) (b t : V) :
    DefinableBoundedFunction₃ (fun i j y => u (i+b*t) j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

/-- The parameter in the high bits may have a different width from the vertex. -/
def TestSupply (n N R D W : V) : Prop :=
  ∀ P : V → V → Prop, 𝚺ᴬ₀.DefinableRel P → ∃ u, FamilyTree P n N R D W u

theorem TestSupply.grid (fam : TestSupply n N R D W) (l : Brief b)
    (room : b*m ≤ R) (dv : DefinableBoundedFunction₂ v)
    (small : ∀ t < m, ∀ y < N, v t y ≤ b) :
    ∃ u, GridFamily v m n N b D W u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dv.1
  have := dv.2
  obtain ⟨u,h⟩ := fam (fun z y => z%b < v (z/b) y) (by definability)
  refine ⟨_,l.threshold_rows h.1 W,?_⟩
  intro t ht
  have row : FamilyTree (fun i y => i < v t y) n N b D W (fun i j y => u (i+b*t) j y) := by
    refine ⟨reindex_rows h.1 b t,?_⟩
    intro i hi
    have e := h.2 _ ((pack_lt hi ht).trans_le room)
    dsimp only at e
    rwa [low_pack hi,high_pack hi] at e
  have d : DefinableBoundedFunction₃ (fun i j y => W*u (i+b*t) j y) := by
    have := h.1.1
    have := h.1.2
    definability
  have x := l.mean_sum (v := fun i y => W*D*truthBit (i < v t y)) d
    (e := fun _ => D) (by definability) (fun i hi => (row.2 i hi).1.mean_tree)
  rw [(sum_constant b D).total_eq] at x
  refine ⟨⟨x.graph,?_,x.upper,x.lower⟩,?_,?_⟩
  · intro y hy
    exact (x.leaf y hy).trans (Sums.total_eq (Sums.scale
      (count_initial_segment l (small t ht y hy)) (W*D)))
  · intro j hj y hy z hz eq
    apply l.identify (family_column d j z)
    intro i hi
    exact congrArg (W*·) ((row.2 i hi).2 j hj _ hy _ hz eq).symm
  · intro j hj y hy
    rw [mul_comm (W*D) b]
    exact (l.tot (family_column d j y)).bound
      (fun i hi => Arithmetic.mul_le_mul_left ((row.2 i hi).1.range j hj y hy))

theorem HasFamilies.grid (fam : HasFamilies n N D W) (l : Brief b)
    (room : b*m ≤ N) (dv : DefinableBoundedFunction₂ v)
    (small : ∀ t < m, ∀ y < N, v t y ≤ b) :
    ∃ u, GridFamily v m n N b D W u :=
  TestSupply.grid (R := N) fam l room dv small

end FFL.FirstOrder.Arithmetic.BoundedPrimes
