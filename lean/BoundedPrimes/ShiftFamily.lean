import BoundedPrimes.ShiftIndex

/-! Uniformly construct all the shear maps indexed by the positions in the combined family. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {l N D W b z i j : V} {r T : V → V → V}


structure ShiftFamily (l N : V) (T : V → V → V) : Prop where
  graph : DefinableBoundedFunction₂ T
  shear : ∀ z, BlockShear (2*l) N (ShiftControl l (lane z) (across z) (distance z)) (T z)

def FamilyImage (l N z y x : V) : Prop :=
  ChangePrefix (2*l) N (ShiftControl l (lane z) (across z) (distance z)) (2*l) y x

lemma family_image (hn : Exponential (2*l) N) (z y : V) : ∃! x, FamilyImage l N z y x := by
  obtain ⟨T,_,run⟩ := prefix_map hn (M := ShiftControl l (lane z) (across z) (distance z)) inferInstance
  refine ⟨_,run (2*l) y,?_⟩
  intro x hx
  apply word_ext hn hx.1 (run _ _).1
  exact fun i hi => (hx.2 i hi).trans ((run _ _).2 i hi).symm

theorem shift_family (hn : Exponential (2*l) N) : ∃ T, ShiftFamily l N T := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let T := fun z y => Classical.choose! (family_image hn z y)
  have spec (z y x : V) : x = T z y ↔ FamilyImage l N z y x := Classical.choose!_eq_iff_right _
  have dg : 𝚺ᴬ₀.DefinableRel₃ (fun x z y => FamilyImage l N z y x) := by
    unfold FamilyImage ChangePrefix ShiftControl axis across distance lane
    definability
  exact ⟨T,⟨⟨⟨&N,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,fun z y _ => (spec z y _).mp rfl⟩⟩

noncomputable def moved (l : V) (T r : V → V → V) (z y : V) := r (sourceAxis l z) (T z y)

theorem ShiftFamily.moved_def (h : ShiftFamily l N T) (dr : DefinableBoundedFunction₂ r) :
    DefinableBoundedFunction₂ (moved l T r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := dr.1
  have := dr.2
  unfold moved sourceAxis axis sourceIndex lane
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
