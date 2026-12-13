import BoundedPrimes.UnionCorrection

/-! Read a uniformly computed rectangle of trees along either axis, with the same numerator at each entry. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {R : V → V → V → Prop}

structure RectangleTrees (R : V → V → V → Prop) (n N q c D W : V)
    (G : V → V → V → V) : Prop where
  graph : DefinableBoundedFunction₃ G
  tree : ∀ i < q, ∀ a < c, Estimates (R i a) n N D W (G (a+c*i)) ∧ SuffixOnly n N (G (a+c*i))

theorem TestSupply.rectangle (fam : TestSupply n N (c*q) D W)
    (dr : 𝚺ᴬ₀.DefinableRel₃ R) : ∃ G, RectangleTrees R n N q c D W G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun t y => R (t/c) (t%c) y) := by definability
  obtain ⟨G,g⟩ := fam _ d
  refine ⟨G,g.1,?_⟩
  intro i hi a ha
  have e := g.2 _ (pack_lt ha hi)
  simpa only [low_pack ha,high_pack ha] using e

noncomputable def tableRoot (G : V → V → V → V) (n c i a : V) := G (a+c*i) n 0

namespace RectangleTrees

variable (h : RectangleTrees R n N q c D W G)
include h

lemma row (hi : i < q) : FamilyTree (R i) n N c D W (fun a => G (a+c*i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  exact ⟨by definability,h.tree i hi⟩

lemma column (ha : a < c) :
    FamilyTree (fun i => R i a) n N q D W (fun i => G (a+c*i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  exact ⟨by definability,fun i hi => h.tree i hi a ha⟩

lemma roots : DefinableBoundedFunction₂ (tableRoot G n c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  unfold tableRoot
  definability

end RectangleTrees

def MovedEvent (X : V → V → Prop) (Z : V → V → V → V) (i a y : V) : Prop :=
  X i (Z i a y)

def Collide (X : V → V → Prop) (Z : V → V → V → V) (q p a y : V) : Prop :=
  DoubleHit q (fun i => MovedEvent X Z i a y) p

theorem moved_event_defined (dx : 𝚺ᴬ₀.DefinableRel X) (dz : DefinableBoundedFunction₃ Z₀) :
    𝚺ᴬ₀.DefinableRel₃ (MovedEvent X Z₀) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  unfold MovedEvent
  definability

theorem collide_defined (dx : 𝚺ᴬ₀.DefinableRel X) (dz : DefinableBoundedFunction₃ Z₀) (q : V) :
    𝚺ᴬ₀.DefinableRel₃ (Collide X Z₀ q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  unfold Collide DoubleHit MovedEvent
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
