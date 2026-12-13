import BoundedPrimes.ControlledXor

/-! A uniform map that reads the bits of a word in a prescribed order, including arbitrary transpositions. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {σ : V → V}

def ReadBits (n N : V) (σ : V → V) (y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ digit (σ i) y = 1

theorem reorder_exists (hn : Exponential n N) (dσ : DefinableBoundedFunction₁ σ) (y : V) :
    ∃! z, ReadBits n N σ y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dσ.1
  have := dσ.2
  have dp : 𝚺ᴬ₀.DefinablePred (fun i => digit (σ i) y = 1) := by definability
  exact bit_comprehension (P := fun i => digit (σ i) y = 1) hn

theorem reorder_map (hn : Exponential n N) (dσ : DefinableBoundedFunction₁ σ) :
    ∃ T : V → V, DefinableBoundedFunction₁ T ∧ ∀ y, ReadBits n N σ y (T y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dσ.1
  have := dσ.2
  have d : 𝚺ᴬ₀.DefinableRel (fun z y => ReadBits n N σ y z) := by unfold ReadBits; definability
  let T := fun y => Classical.choose! (reorder_exists hn dσ y)
  have spec (y z : V) : z = T y ↔ ReadBits n N σ y z := Classical.choose!_eq_iff_right _
  exact ⟨T,⟨⟨&N,fun v => ((spec (v 0) _).mp rfl).1.le⟩,
    d.of_iff (fun v => spec (v 1) (v 0))⟩,fun y => (spec y _).mp rfl⟩

open Classical in
noncomputable def exchange (u v i : V) : V := if i=u then v else if i=v then u else i

lemma exchange_defined (u v : V) : DefinableBoundedFunction₁ (exchange u v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun z i =>
    (i=u ∧ z=v) ∨ (i≠u ∧ ((i=v ∧ z=u) ∨ (i≠v ∧ z=i)))) := by definability
  have db : DefinableBoundedFunction₁ (fun i => u+v+i) := by definability
  obtain ⟨t,ht⟩ := db.1
  refine ⟨⟨t,fun w => le_trans ?_ (ht w)⟩,d.of_iff ?_⟩
  · by_cases a : w 0 = u
    · simp [exchange,a]
    · unfold exchange; split_ifs <;> simp
  · intro w
    by_cases e : w 1 = u <;> by_cases b : w 1 = v <;> simp [exchange,e,b]; grind

lemma exchange_spec (u v : V) (i : V) : exchange u v (exchange u v i) = i := by
  unfold exchange
  split_ifs <;> grind

end FFL.FirstOrder.Arithmetic.BoundedPrimes
