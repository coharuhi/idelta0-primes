import BoundedPrimes.SwapMean

/-! Compare the endpoints of a boundedly defined sequence of tests using bounded induction on the roots. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma apart_chain {u : V → V} (du : DefinableBoundedFunction₁ u)
    (step : ∀ i < k, ¬ Apart E (u i) (u (i+1))) :
    ¬ Apart (k*E) (u 0) (u k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  suffices ∀ j ≤ k, u 0 ≤ u j + j*E ∧ u j ≤ u 0 + j*E by
    exact fun e => e.elim (this k le_rfl).1.not_gt (this k le_rfl).2.not_gt
  intro j
  induction j using ISigma0.succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    intro top
    have lt := succ_le_iff_lt.mp top
    obtain ⟨le,ge⟩ := ih lt.le
    have left := le_of_not_gt (fun e => step i lt (.inl e))
    have right := le_of_not_gt (fun e => step i lt (.inr e))
    rw [add_mul,one_mul]
    exact ⟨le.trans ((add_le_add_left left _).trans_eq (by ac_rfl)),
      right.trans ((add_le_add_left ge _).trans_eq (by ac_rfl))⟩

theorem pair_chain (hn : Exponential n N) {u : V → V → V → V} {v : V → V → V}
    (du : DefinableBoundedFunction₃ u)
    (trees : ∀ t ≤ k, MeanTree n N E (v t) (u t) ∧ SuffixOnly n N (u t))
    (step : ∀ i < k, ∃ a, PairEqual n N a (v i) (v (i+1))) :
    ¬ Apart (k*(n*(E+E))) (u 0 n 0) (u k n 0) := by
  apply apart_chain (k := k) (family_column du n 0)
  intro i hi
  obtain ⟨a,e⟩ := step i hi
  obtain ⟨h,hr⟩ := trees i hi.le
  obtain ⟨g,hs⟩ := trees _ (succ_le_iff_lt.mpr hi)
  exact h.pair_compare g hr hs hn e

theorem FamilyTree.chain {P : V → V → Prop} {u : V → V → V → V}
    (h : FamilyTree P n N K D W u) (hn : Exponential n N) (hk : k < K)
    (step : ∀ i < k, ∃ a, PairEqual n N a (fun y => (truthBit (P i y) : V))
      (fun y => truthBit (P (i+1) y))) :
    ¬ Apart (k*(n*(D+D))) (W*u 0 n 0) (W*u k n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have du : DefinableBoundedFunction₃ (fun t j y => W*u t j y) := by definability
  apply pair_chain hn (v := fun t y => W*D*truthBit (P t y)) du
  · intro t ht
    obtain ⟨s,e⟩ := h.2 t (ht.trans_lt hk)
    exact ⟨s.mean_tree,fun j hj _ hy _ hz eq => congrArg (W*·) (e j hj _ hy _ hz eq)⟩
  · intro i hi
    obtain ⟨a,e⟩ := step i hi
    refine ⟨a,fun y hy => ?_⟩
    exact (mul_add _ _ _).symm.trans ((congrArg (W*D*·) (e y hy)).trans (mul_add _ _ _))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
