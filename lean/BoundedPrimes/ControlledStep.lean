import BoundedPrimes.ControlledBits

/-! At each step precompose the previous transformation with the controlled flip of a single input bit. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V → V} {M : V → V → Prop}


theorem change_step (hn : Exponential n N) (stable : StableControls n N M)
    (run : ∀ j y, ChangePrefix n N M j y (T j y)) (hj : j < n) :
    ∃ a < N, ∃ U : V → V, PairAction n N a U ∧ ∀ y < N, T (j+1) y = T j (U y) := by
  obtain ⟨a,ha,flip⟩ := one_flip hn hj
  have preserve (y : V) (hy : y < N) :=
    stable j hj y hy _ (xor_bits hn hy a).1 (flip y hy).1
  refine ⟨a,ha,toggleBy n N a (M j),toggle_action hn
    (fun y hy => (preserve y hy).1.symm),?_⟩
  intro y hy
  apply word_ext hn (run _ _).1 (run _ _).1
  intro i hi
  rw [(run _ _).2 i hi,(run _ _).2 i hi]
  by_cases e : M j y
  · rw [show toggleBy n N a (M j) y = xorWord n N y a by simp [toggleBy,e]]
    rcases lt_trichotomy i j with l | rfl | l
    · rw [← (flip y hy).1 i hi l.ne,← (preserve y hy).2 e i l.le]
      simp [l,l.trans (lt_add_one j)]
    · simp [e,(flip y hy).2]
    · rw [← (flip y hy).1 i hi l.ne']
      simp [(succ_le_iff_lt.mpr l).not_gt,l.not_gt]
  · rw [show toggleBy n N a (M j) y = y by simp [toggleBy,e]]
    rcases lt_trichotomy i j with l | rfl | l
    · simp [l,l.trans (lt_add_one j)]
    · simp [e]
    · simp [(succ_le_iff_lt.mpr l).not_gt,l.not_gt]

theorem controlled_mean (hn : Exponential n N) (stable : StableControls n N M)
    (run : ∀ j y, ChangePrefix n N M j y (T j y))
    {u : V → V → V → V} (du : DefinableBoundedFunction₃ u)
    (trees : ∀ t ≤ n, MeanTree n N E (fun y => f (T t y)) (u t) ∧ SuffixOnly n N (u t)) :
    ¬ Apart (n*(n*(E+E))) (u 0 n 0) (u n n 0) := by
  apply pair_chain hn (v := fun t y => f (T t y)) du trees
  intro j hj
  obtain ⟨a,_,U,action,e⟩ := change_step hn stable run hj
  exact ⟨a,action.equal (fun y hy => congrArg f (e y hy)) hn⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
