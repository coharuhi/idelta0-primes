import BoundedPrimes.IntersectionMixing

/-! Use the two-point curve permutation from Section 5 to generate pairwise independent walk words with two field elements. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}


namespace WordField

variable (F : WordField p)

noncomputable def walkWord (c z : V) := F.curve 0 (c+1) (z%p) (z/p)

theorem walk_word_defined : DefinableBoundedFunction₂ F.walkWord := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold walkWord curve
  definability

theorem walk_word_range (hc : c < p) (hi : i < c) (hz : z < p*p) : F.walkWord i z < p :=
  F.curve_lt F.pow.pos ((succ_le_iff_lt.mpr hi).trans_lt hc) (mod_lt _ F.pow.pos)
    (div_lt_of_lt_mul hz)

theorem word_permutation (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    PermutationGraph (p*p) (fun z k => F.walkWord i z = k%p ∧ F.walkWord j z = k/p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  refine ⟨by definability,?_,?_⟩
  · intro z hz
    exact pair_outputs (R := fun a => F.walkWord i z = a) (T := fun b => F.walkWord j z = b)
      ⟨_,⟨F.walk_word_range hc hi hz,rfl⟩,fun _ e => e.2.symm⟩
      ⟨_,⟨F.walk_word_range hc hj hz,rfl⟩,fun _ e => e.2.symm⟩
  · intro k hk
    have ti := (succ_le_iff_lt.mpr hi).trans_lt hc
    have tj := (succ_le_iff_lt.mpr hj).trans_lt hc
    obtain ⟨a,ha,b,hb,h,g,r⟩ := F.curve_two_points F.pow.pos ti tj
      (pos_iff_one_le.mpr le_add_self).ne'
      (pos_iff_one_le.mpr le_add_self).ne' (fun e => ne (add_right_cancel e))
      (mod_lt k F.pow.pos) (div_lt_of_lt_mul hk)
    exact pair_unique (R := fun a b => F.curve 0 (i+1) a b = k%p ∧ F.curve 0 (j+1) a b = k/p)
      ⟨a,ha,b,hb,⟨h,g⟩,fun u hu v hv e => r u hu v hv e.1 e.2⟩

theorem uniform_walk_words (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    UniformPair p 1 (F.walkWord i) (F.walkWord j) := by
  have g := F.word_permutation hc hi hj ne
  refine ⟨matrix_row F.walk_word_defined i,matrix_row F.walk_word_defined j,?_⟩
  rw [_root_.mul_one]
  refine ⟨_,g.formula,g.forward,g.backward,?_⟩
  intro z _ k hk e
  have h : k%(p*p) = k := by simpa using low_pack hk 0
  rwa [h]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
