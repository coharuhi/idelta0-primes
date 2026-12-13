import BoundedPrimes.OrthogonalSum

/-! A single bounded graph for all coordinate flips. The off-range value is the input represented on n bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i l u v : V} {F₀ F₁ G₀ G₁ : V → V}


def BitComplement (n N j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ ((digit i y = 1) ↔ i ≠ j)

theorem complement_exists (hn : Exponential n N) (j y : V) : ∃! z, BitComplement n N j y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun i => (digit i y = 1) ↔ i ≠ j) := by definability
  exact bit_comprehension (P := fun i => (digit i y = 1) ↔ i ≠ j) hn

noncomputable def flipAt (hn : Exponential n N) (j y : V) := Classical.choose! (complement_exists hn j y)

lemma flipAt_spec (hn : Exponential n N) (j y : V) : BitComplement n N j y (flipAt hn j y) :=
  (Classical.choose!_eq_iff_right (complement_exists hn j y)).mp rfl

theorem flipAt_defined (hn : Exponential n N) : DefinableBoundedFunction₂ (flipAt hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel₃ (fun z j y => BitComplement n N j y z) := by
    unfold BitComplement
    definability
  exact ⟨⟨&N,fun v => (flipAt_spec hn (v 0) (v 1)).1.le⟩,
    d.of_iff (fun _ => Classical.choose!_eq_iff_right _)⟩

lemma flipAt_axis (hn : Exponential n N) (hj : j < n) (y : V) : AxisFlip n j y (flipAt hn j y) := by
  have e := (flipAt_spec hn j y).2
  constructor
  · intro i hi ne
    symm
    apply same_digit_by_one
    exact (e i hi).trans ⟨fun h => h.mpr ne,fun h => ⟨fun _ => ne,fun _ => h⟩⟩
  · intro eq
    have q := e j hj
    rw [eq] at q
    simp at q

lemma flipAt_mask (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, flipAt hn j y = xorWord n N y a := by
  obtain ⟨a,ha,flip⟩ := axis_mask hn hj
  refine ⟨a,ha,?_⟩
  intro y hy
  apply word_ext hn (flipAt_spec hn _ _).1 (xor_bits hn hy a).1
  intro i hi
  have f := flipAt_axis hn hj y
  by_cases e : i = j
  · subst i; rw [flip_distinct f.2 (flip y hy).2]
  · rw [← f.1 i hi e,← (flip y hy).1 i hi e]

theorem SuffixOnly.reveal (h : SuffixOnly n N r) (hn : Exponential n N) (hj : j < n) :
    RevealAt n N j (r j) (fun y => r j (flipAt hn j y)) := by
  obtain ⟨a,_,eq⟩ := flipAt_mask hn hj
  have flip (y : V) (hy : y < N) : AxisFlip n j y (xorWord n N y a) := by
    rw [← eq y hy]
    exact flipAt_axis hn hj y
  intro y hy z hz prior
  dsimp only
  rw [eq y hy,eq z hz]
  exact suffix_difference hn hj h flip y hy z hz prior

end FFL.FirstOrder.Arithmetic.BoundedPrimes
