import BoundedPrimes.BlockPermutation

/-! Exact short block averaging for any ordered subset of positions. The trees for the sections keep the unused variables. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {p : V → V} {T : V → V → V} {t i : V}


theorem block_average (hn : Exponential n N) (hk : Exponential k K)
    (l : Brief K) (pos : Positions p k n) (dp : DefinableBoundedFunction₁ p)
    (dt : DefinableBoundedFunction₂ T) (fill : ∀ t y, Filled n N k p t y (T t y))
    (df : DefinableBoundedFunction₁ f) (h : MeanTree n N E f r) (hr : SuffixOnly n N r)
    {u : V → V → V → V} (du : DefinableBoundedFunction₃ u)
    (trees : ∀ t < K, MeanTree n N F (fun y => f (T t y)) (u t)) :
    ¬ Apart (n*(K*E+K*F)) (K*r n 0) (total K (fun t => u t n 0)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := df.1
  have := df.2
  have dm : DefinableBoundedFunction₁ (interleave hn k p) := ⟨inferInstance,inferInstance⟩
  apply mask_section_average hn l h hr dm du (v := fun t y => f (T t y)) trees
  intro y hy
  have perm := block_permutation hn hk pos dt fill hy
  have d : DefinableBoundedFunction₁ (fun a => f (xorWord n N y (interleave hn k p a))) := by
    unfold xorWord
    definability
  exact l.reindex l perm.formula d perm.forward perm.backward (fun _ _ _ _ e => congrArg f e)

theorem indicator_sections (hn : Exponential n N) (hk : Exponential k K)
    (l : Brief K) (pos : Positions p k n) (dp : DefinableBoundedFunction₁ p)
    (dt : DefinableBoundedFunction₂ T) (fill : ∀ t y, Filled n N k p t y (T t y))
    (dA : 𝚺ᴬ₀.DefinablePred A) (h : Estimates A n N D W r) (hr : SuffixOnly n N r)
    {u : V → V → V → V} (trees : FamilyTree (fun t y => A (T t y)) n N K D W u) :
    ¬ Apart (n*(K*D+K*D)) (K*(W*r n 0)) (W*total K (fun t => u t n 0)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.1.1
  have := trees.1.2
  have du : DefinableBoundedFunction₃ (fun t j y => W*u t j y) := by definability
  have df : DefinableBoundedFunction₁ (fun y => W*D*truthBit (A y)) := by
    have scale {g : V → V} (dg : DefinableBoundedFunction₁ g) :
        DefinableBoundedFunction₁ (fun y => W*D*g y) := by
      have := dg.1
      have := dg.2
      definability
    exact scale (bit_defined A)
  rw [← l.times (family_column trees.1 n 0)]
  exact block_average hn hk l pos dp dt fill df h.mean_tree
    (fun j hj _ hy _ hz eq => congrArg (W*·) (hr j hj _ hy _ hz eq)) du
    (fun t ht => (trees.2 t ht).1.mean_tree)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
