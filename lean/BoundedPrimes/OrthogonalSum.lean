import BoundedPrimes.GridSumTree

/-! Quantitative orthogonality for a short family of signed tests. Includes existence of all four trees compared in the conclusion. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {P Q : V → V → V} {U T : V → V → V → V}


lemma gram_bound (hp : ∀ i < k, ∀ y < N, P i y ≤ b)
    (hq : ∀ i < k, ∀ y < N, Q i y ≤ b) {z : V} (hz : z < k*k) (hy : y < N) :
    plusGram k P Q z y ≤ b*b+b*b ∧ minusGram k P Q z y ≤ b*b+b*b := by
  have pos : 0 < k := lt_of_not_ge (fun h => by
    rw [le_antisymm h (Arithmetic.zero_le k),zero_mul] at hz
    exact (Arithmetic.zero_le z).not_gt hz)
  have lo := mod_lt z pos
  have hi := div_lt_of_lt_mul hz
  exact ⟨add_le_add (times_le (hp _ lo _ hy) (hp _ hi _ hy))
    (times_le (hq _ lo _ hy) (hq _ hi _ hy)),
    add_le_add (times_le (hp _ lo _ hy) (hq _ hi _ hy))
    (times_le (hq _ lo _ hy) (hp _ hi _ hy))⟩

theorem orthogonal_sum (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q)
    (hp : ∀ i < k, ∀ y < N, P i y ≤ b) (hq : ∀ i < k, ∀ y < N, Q i y ≤ b)
    (sep : FlipSeparated n N k P Q) :
    let E := (b*b+b*b)*D
    ∃ r s t u,
      MeanTree n N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) r ∧
      MeanTree n N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree n N (k*E) (fun y => W*D*diagonalSum k (plusGram k P Q) y) t ∧
      MeanTree n N (k*E) (fun y => W*D*diagonalSum k (minusGram k P Q) y) u ∧
      SuffixOnly n N r ∧ SuffixOnly n N s ∧ SuffixOnly n N t ∧ SuffixOnly n N u ∧
      ¬ Apart (k*(k*(n*(E+E)))) (r n 0 + u n 0) (s n 0 + t n 0) := by
  obtain ⟨da,dc⟩ := gram_graphs dp dq k
  obtain ⟨U,hu⟩ := fam.grid lb room da (fun _ hz _ hy => (gram_bound hp hq hz hy).1)
  obtain ⟨T,ht⟩ := fam.grid lb room dc (fun _ hz _ hy => (gram_bound hp hq hz hy).2)
  obtain ⟨a,ar⟩ := grid_sum (l.mul l) da hu
  obtain ⟨c,cr⟩ := grid_sum (l.mul l) dc ht
  obtain ⟨e,er⟩ := grid_diag l da hu
  obtain ⟨g,gr⟩ := grid_diag l dc ht
  refine ⟨_,_,_,_,⟨a.graph,?_,a.upper,a.lower⟩,⟨c.graph,?_,c.upper,c.lower⟩,
    e,g,ar,cr,er,gr,orthogonal_error hn l sep hu ht⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (W*D*·) (gram_totals l dp dq y).1)
  · intro y hy
    exact (c.leaf y hy).trans (congrArg (W*D*·) (gram_totals l dp dq y).2)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
