import BoundedPrimes.MaskAverage

/-! Replace any ordered set of positions by the bits of a supplied block, leaving all other positions untouched. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {p : V → V} {T : V → V → V} {t i : V}

def Filled (n N k : V) (p : V → V) (t y z : V) : Prop :=
  z < N ∧ Outside p k n y z ∧ ∀ i < k, digit (p i) z = 1 ↔ digit i t = 1


lemma filled_unique (hn : Exponential n N) {x : V} (a : Filled n N k p t y z)
    (b : Filled n N k p t y x) : z = x := by
  apply word_ext hn a.1 b.1
  intro i hi
  by_cases e : ∃ j < k, p j = i
  · obtain ⟨j,hj,rfl⟩ := e
    exact (a.2.2 _ hj).trans (b.2.2 _ hj).symm
  · rw [← a.2.1 i hi e,← b.2.1 i hi e]

theorem fill_exists (hn : Exponential n N) (pos : Positions p k n)
    (dp : DefinableBoundedFunction₁ p) (t y : V) : ∃! z, Filled n N k p t y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  let C := fun i => (∃ j < k, p j = i ∧ digit j t = 1) ∨
    ((¬ ∃ j < k, p j = i) ∧ digit i y = 1)
  have dc : 𝚺ᴬ₀.DefinablePred C := by unfold C; definability
  obtain ⟨z,⟨hz,bits⟩,_⟩ := bit_comprehension (P := C) hn
  have spec : Filled n N k p t y z := by
    refine ⟨hz,?_,?_⟩
    · intro i hi out
      have e : digit i z = 1 ↔ digit i y = 1 := by
        rw [bits i hi]
        have ne : ¬ ∃ j < k, p j = i ∧ digit j t = 1 :=
          fun ⟨j,hj,h,_⟩ => out ⟨_,hj,h⟩
        simp only [C,ne,out,not_false_eq_true,true_and,false_or]
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
        rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;> simp [f,g] at e ⊢
    · intro i hi
      rw [bits _ (pos.inside i hi)]
      constructor
      · rintro (⟨j,hj,eq,e⟩ | ⟨no,_⟩)
        · rwa [pos.inj _ hj _ hi eq] at e
        · exact (no ⟨_,hi,rfl⟩).elim
      · exact fun e => .inl ⟨i,hi,rfl,e⟩
  exact ⟨z,spec,fun _ e => filled_unique hn e spec⟩

theorem fill_map (hn : Exponential n N) (pos : Positions p k n)
    (dp : DefinableBoundedFunction₁ p) :
    ∃ T : V → V → V, DefinableBoundedFunction₂ T ∧ ∀ t y, Filled n N k p t y (T t y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  let T := fun t y => Classical.choose! (fill_exists hn pos dp t y)
  have e (t y z : V) : z = T t y ↔ Filled n N k p t y z := Classical.choose!_eq_iff_right _
  have dg : 𝚺ᴬ₀.DefinableRel₃ (fun z t y => Filled n N k p t y z) := by
    unfold Filled Outside
    definability
  exact ⟨T,⟨⟨&N,fun v => ((e (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => e (v 1) (v 2) (v 0))⟩,fun t y => (e t y _).mp rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
