import BoundedPrimes.PathCount

/-! Each path acts by a permutation. Its inverse has a bounded graph by exchanging the two vertex arguments. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma letter_involution (hn : Exponential (2*l) N) (sh : ShiftFamily l N T) (a : V) (hy : y < N) :
    letter hn T a (letter hn T a y) = y := by
  unfold letter
  by_cases flip : a < 4
  · simp only [ite_eq_left flip]
    apply word_ext hn (flipAt_spec hn _ _).1 hy
    intro i hi
    rw [(flipAt_spec hn _ _).2 i hi,(flipAt_spec hn _ _).2 i hi]
    by_cases eq : i = a <;> simp [eq]
  simp only [ite_eq_right flip]
  by_cases shear : a < 8
  · simp only [ite_eq_left shear]
    have d := shift_block (lane_range (a-4)) (across_range _) (lane_diff _) l (distance (a-4)) N
    have e := sh.shear (a-4) y hy
    exact d.involution hn hy e (sh.shear _ _ e.1)
  simp only [ite_eq_right shear]

lemma letter_reverse (hn : Exponential (2*l) N) (sh : ShiftFamily l N T) (a : V)
    (hx : x < N) (hy : y < N) : letter hn T a x = y ↔ x = letter hn T a y := by
  constructor
  · intro e
    rw [← e,letter_involution hn sh _ hx]
  · intro e
    rw [e,letter_involution hn sh _ hy]

theorem WordPaths.inverse (paths : WordPaths hn L T W) (sh : ShiftFamily l N T)
    (z : V) (hi : i ≤ L) :
    ∀ v < N, ∃ u < N, W z i u = v ∧ ∀ y < N, W z i y = v → y = u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ v hv
    refine ⟨v,hv,paths.zero _ _ hv,?_⟩
    intro y hy e
    rwa [paths.zero _ _ hy] at e
  case succ i ih =>
    intro bound v hv
    have lt := succ_le_iff_lt.mp bound
    obtain ⟨u,hu,e,un⟩ := ih lt.le _ (letter_value hn sh hv (slot 4 16 z i)).1
    refine ⟨u,hu,?_,?_⟩
    · rw [paths.step z i lt u hu,letter_reverse hn sh _ (paths.range z i u) hv]
      exact e
    · intro y hy h
      rw [paths.step z i lt y hy,letter_reverse hn sh _ (paths.range z i y) hv] at h
      exact un y hy h

theorem WordPaths.permutation (paths : WordPaths hn L T W) (sh : ShiftFamily l N T)
    (z : V) (hi : i ≤ L) : PermutationGraph N (fun y x => W z i x = y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  refine ⟨by definability,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,e,u⟩ := paths.inverse sh z hi y hy
    exact ⟨x,⟨hx,e⟩,fun v h => u v h.1 h.2⟩
  · exact fun x _ => ⟨_,⟨paths.range z i x,rfl⟩,fun y h => h.2.symm⟩

lemma WordPaths.image (paths : WordPaths hn L T W) (z i : V) (x : V) (A : V → Prop) :
    A (W z i x) ↔ ∃ y < N, A y ∧ W z i x = y := by
  constructor
  · exact fun h => ⟨_,paths.range z i x,h,rfl⟩
  · rintro ⟨_,_,h,rfl⟩
    exact h

end FFL.FirstOrder.Arithmetic.BoundedPrimes
