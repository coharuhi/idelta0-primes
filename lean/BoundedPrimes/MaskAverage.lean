import BoundedPrimes.ShearCounting

/-! Short averages do not require changing the averaging order. Translate the given tree by every mask, sum, and compare the leaves. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {m : V → V} {u : V → V → V → V} {v : V → V → V}

lemma translated_graph (h : MeanTree n N E f r) (dm : DefinableBoundedFunction₁ m) :
    DefinableBoundedFunction₃ (fun t j y => r j (xorWord n N y (m t))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := dm.1
  have := dm.2
  unfold xorWord
  definability

theorem MeanTree.mask_sum (h : MeanTree n N E f r) (hn : Exponential n N)
    (l : Brief k) (dm : DefinableBoundedFunction₁ m) :
    MeanTree n N (k*E) (fun y => total k (fun t => f (xorWord n N y (m t))))
      (fun j y => total k (fun t => r j (xorWord n N y (m t)))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  rw [← (sum_constant k E).total_eq]
  exact l.mean_sum (v := fun t y => f (xorWord n N y (m t))) (translated_graph h dm)
    (by definability) (fun t _ => h.translate hn (m t))

theorem MeanTree.compare_exact (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hn : Exponential n N) (e : ∀ y < N, f y = g y) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  have l := h.compare k hn (a := 0) (fun i hi => by rw [e i hi,add_zero]) le_rfl _ hn.range_pos
  have t := k.compare h hn (a := 0) (fun i hi => by rw [e i hi,add_zero]) le_rfl _ hn.range_pos
  rw [zero_add] at l
  rw [zero_add,add_comm F E] at t
  exact fun bad => bad.elim l.not_gt t.not_gt

theorem mask_section_average (hn : Exponential n N) (l : Brief k)
    (h : MeanTree n N E f r) (hr : SuffixOnly n N r)
    (dm : DefinableBoundedFunction₁ m) (du : DefinableBoundedFunction₃ u)
    (trees : ∀ t < k, MeanTree n N F (v t) (u t))
    (exact_rows : ∀ y < N, total k (fun t => f (xorWord n N y (m t))) =
      total k (fun t => v t y)) :
    ¬ Apart (n*(k*E+k*F)) (k*r n 0) (total k (fun t => u t n 0)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : DefinableBoundedFunction₁ (fun _ : V => F) := by definability
  have g := l.mean_sum du de trees
  rw [(sum_constant k F).total_eq] at g
  have e := (h.mask_sum hn l dm).compare_exact g hn exact_rows
  have root : total k (fun t => r n (xorWord n N 0 (m t))) = k*r n 0 :=
    ((sum_constant k (r n 0)).congr (fun t _ =>
      hr.root hn.range_pos (xor_bits hn hn.range_pos (m t)).1)).total_eq
  change ¬ Apart _ (total k (fun t => r n (xorWord n N 0 (m t)))) _ at e
  rwa [root] at e

end FFL.FirstOrder.Arithmetic.BoundedPrimes
