import BoundedPrimes.MeanChain

/-! A uniform family of partial bit changes. Earlier controls must be insensitive to the single bit currently being changed. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V → V} {M : V → V → Prop}


def DiffersOnly (n j y z : V) : Prop :=
  ∀ i < n, i ≠ j → digit i y = digit i z

def StableControls (n N : V) (M : V → V → Prop) : Prop :=
  ∀ j < n, ∀ y < N, ∀ z < N, DiffersOnly n j y z →
    (M j y ↔ M j z) ∧ (M j y → ∀ i ≤ j, (M i y ↔ M i z))

def ChangePrefix (n N : V) (M : V → V → Prop) (j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ ((digit i y = 1) ↔ ¬ (i < j ∧ M i y))

theorem prefix_map (hn : Exponential n N) (dM : 𝚺ᴬ₀.DefinableRel M) :
    ∃ T : V → V → V, DefinableBoundedFunction₂ T ∧ ∀ j y, ChangePrefix n N M j y (T j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ex (j y : V) : ∃! z, ChangePrefix n N M j y z := by
    have d : 𝚺ᴬ₀.DefinablePred (fun i => (digit i y = 1) ↔ ¬ (i < j ∧ M i y)) := by definability
    exact bit_comprehension (P := fun i => (digit i y = 1) ↔ ¬ (i < j ∧ M i y)) hn
  let T := fun j y => Classical.choose! (ex j y)
  have spec (j y z : V) : z = T j y ↔ ChangePrefix n N M j y z := Classical.choose!_eq_iff_right _
  have dg : 𝚺ᴬ₀.DefinableRel₃ (fun z j y => ChangePrefix n N M j y z) := by
    unfold ChangePrefix
    definability
  exact ⟨T,⟨⟨&N,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,fun j y => (spec j y _).mp rfl⟩

lemma ChangePrefix.start (hn : Exponential n N) (h : ChangePrefix n N M 0 y z)
    (hy : y < N) : z = y := by
  apply word_ext hn h.1 hy
  intro i hi
  simp [h.2 i hi]

lemma one_flip (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, DiffersOnly n j y (xorWord n N y a) ∧
      (digit j (xorWord n N y a) = 1 ↔ digit j y ≠ 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun i => i = j) := by definability
  obtain ⟨a,⟨ha,bits⟩,_⟩ := bit_comprehension (P := fun i => i=j) hn
  refine ⟨a,ha,fun y hy => ⟨fun i hi ne =>
    (xor_unchanged hn hy hi (mt (bits i hi).mp ne)).symm,?_⟩⟩
  rw [(xor_bits hn hy a).2 j hj,(bits j hj).mpr rfl]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
