import BoundedPrimes.FillBlock

/-! As a short block varies, the words obtained by replacement and by XOR enumerate precisely the same subcube. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {p : V → V} {T : V → V → V} {t i : V}


lemma read_block (hk : Exponential k K) (dp : DefinableBoundedFunction₁ p)
    (z : V) : ∃! t, t < K ∧ ∀ i < k, digit (p i) z = 1 ↔ digit i t = 1 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have d : 𝚺ᴬ₀.DefinablePred (fun i => digit (p i) z = 1) := by definability
  obtain ⟨t,⟨ht,e⟩,un⟩ := bit_comprehension (P := fun i => digit (p i) z = 1) hk
  exact ⟨t,⟨ht,fun i hi => (e i hi).symm⟩,fun a ha =>
    un a ⟨ha.1,fun i hi => (ha.2 i hi).symm⟩⟩

theorem block_permutation (hn : Exponential n N) (hk : Exponential k K)
    [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p] (pos : Positions p k n)
    (dt : DefinableBoundedFunction₂ T) (fill : ∀ t y, Filled n N k p t y (T t y))
    (hy : y < N) : PermutationGraph K
      (fun a t => xorWord n N y (interleave hn k p a) = T t y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dt.1
  have := dt.2
  obtain ⟨forward,back⟩ := subcube_bijection hn hk pos hy
  refine ⟨?_,?_,fun t _ => back _ (fill t y).1 (fill t y).2.1⟩
  · unfold xorWord
    definability
  intro a ha
  obtain ⟨hz,out⟩ := forward a ha
  obtain ⟨t,⟨ht,e⟩,un⟩ := read_block hk (p := p) ⟨inferInstance,inferInstance⟩
    (xorWord n N y (interleave hn k p a))
  refine ⟨t,⟨ht,filled_unique hn ⟨hz,out,e⟩ (fill t y)⟩,?_⟩
  rintro t' ⟨ht',eq⟩
  apply un t'
  rw [eq]
  exact ⟨ht',(fill t' y).2.2⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
