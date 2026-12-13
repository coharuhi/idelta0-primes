import BoundedPrimes.Telescope

/-! The reveal coordinates of any suffix tree are a uniformly defined flip-separated family. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


noncomputable def siblingValues (hn : Exponential n N) (r : V → V → V) (j y : V) :=
  r j (flipAt hn j y)

lemma sibling_graph (hn : Exponential n N) (dr : DefinableBoundedFunction₂ r) :
    DefinableBoundedFunction₂ (siblingValues hn r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  have := (flipAt_defined hn).1
  have := (flipAt_defined hn).2
  unfold siblingValues
  definability

theorem reveal_separated (hn : Exponential n N) (hr : SuffixOnly n N r) :
    FlipSeparated n N n r (siblingValues hn r) := by
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i,hi,.inl ⟨(hr.reveal hn hi).odd,(hr.reveal hn hj).even hj lt⟩⟩
  · exact ⟨j,hj,.inr ⟨(hr.reveal hn hj).odd,(hr.reveal hn hi).even hi gt⟩⟩

theorem reveal_energy (hn : Exponential n N) (fam : HasFamilies n N D W)
    (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(n*n) ≤ N)
    (h : MeanTree n N E f r) (hr : SuffixOnly n N r) (cap : ∀ i < n, ∀ y < N, r i y ≤ b) :
    let Q := siblingValues hn r
    let J := (b*b+b*b)*D
    (∀ y < N, ¬ Apart (n*(2*E)) (vectorSum n r y+2*r n 0) (vectorSum n Q y+2*f y)) ∧
    ∃ a s t u,
      MeanTree n N (n*n*J) (fun y => W*D*((vectorSum n r y)^2+(vectorSum n Q y)^2)) a ∧
      MeanTree n N (n*n*J) (fun y => W*D*(2*vectorSum n r y*vectorSum n Q y)) s ∧
      MeanTree n N (n*J) (fun y => W*D*diagonalSum n (plusGram n r Q) y) t ∧
      MeanTree n N (n*J) (fun y => W*D*diagonalSum n (minusGram n r Q) y) u ∧
      SuffixOnly n N a ∧ SuffixOnly n N s ∧ SuffixOnly n N t ∧ SuffixOnly n N u ∧
      ¬ Apart (n*(n*(n*(J+J)))) (a n 0 + u n 0) (s n 0 + t n 0) := by
  have l := (tree_height_short hn).mono (le_self_add : n ≤ n+1)
  exact ⟨fun _ hy => h.telescope hr hn hy,
    orthogonal_sum hn fam l lb room h.graph (sibling_graph hn h.graph) cap
      (fun i hi y _ => cap i hi _ (flipAt_spec hn i y).1) (reveal_separated hn hr)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
