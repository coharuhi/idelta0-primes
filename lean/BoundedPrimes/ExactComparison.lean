import BoundedPrimes.TreeScale

/-! A count with a boundedly definable running sum has its expected density to within n/W. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma tree_scale_def (df : DefinableBoundedFunction₁ f) (a : V) :
    DefinableBoundedFunction₁ (fun i => a*f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  definability

theorem Estimates.exact_count (h : Estimates A n N D W r) (hr : SuffixOnly n N r)
    (hn : Exponential n N) (cnt : CountOf N A b) :
    ¬ Apart (n*(N*D)) (N*(W*r n 0)) ((W*D)*b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨R,run,rfl⟩ := cnt
  have := run.bounded
  have := run.formula
  have := h.bounded
  have := h.formula
  have dn := node_defined (R := R) N
  have dr : DefinableBoundedFunction₁ (asTree hn W r) := by unfold asTree; definability
  have ex : AverageTree N 0 (node N R) := by
    constructor <;> intro z hz lz <;> simp [node_step hn.range_pow2 run hz lz]
  have e := AverageTree.bound hn (tree_scale_def dr N) (tree_scale_def dn (W*D))
    ((h.tree hn).tree.times N) (times_exact ex (W*D)) (fun i hi => by
      rw [(h.tree hn).leaf _ hi,node_leaf hn.range_pow2 run hi]
      ac_rfl)
  have root : asTree hn W r 1 = W*r n 0 := by
    rw [asTree,log_one,sub_zero,hr.root (padded_spec hn 1).1 hn.range_pos]
  rwa [add_zero,root,node_root run] at e

end FFL.FirstOrder.Arithmetic.BoundedPrimes
