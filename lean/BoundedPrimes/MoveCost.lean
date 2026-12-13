import BoundedPrimes.GapSquares

/-! Uniform bounds on the cost of substituting a move into a bounded integer test. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {M : V → V → Prop}

def MoveCost (n N w a b : V) (T : V → V) : Prop :=
  ∀ p : V → V, DefinableBoundedFunction₁ p → (∀ y < N, p y ≤ b) →
    MeanLE n N w a p (fun y => p (T y)) ∧ MeanLE n N w a (fun y => p (T y)) p

theorem shear_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b*(n+1) ≤ R)
    (stable : StableControls n N M) (dM : 𝚺ᴬ₀.DefinableRel M)
    (act : BlockShear n N M T) :
    MoveCost n N (W*D) (fee n (b*D) (n*(n*(b*D+b*D)))) b T := by
  intro p dp hp
  have e : Compared n N (b*D) (n*(n*(b*D+b*D))) (fun y => W*D*p y) (fun y => W*D*p (T y)) :=
    grid_chain fam hn l room stable dM dp hp act
  exact ⟨e.mean_le,e.reverse.mean_le⟩

theorem grid_test (fam : TestSupply n N R D W) (l : Brief b) (room : b ≤ R)
    (df : DefinableBoundedFunction₁ f) (small : ∀ y < N, f y ≤ b) :
    ∃ r, MeanTree n N (b*D) (fun y => W*D*f y) r ∧ SuffixOnly n N r ∧
      ∀ i ≤ n, ∀ y < N, r i y ≤ W*D*b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  obtain ⟨u,h⟩ := fam.grid (v := fun _ y => f y) l (m := 1) (by rwa [mul_one])
    (by definability) (fun _ _ => small)
  exact ⟨_,h.2 _ zero_lt_one⟩

theorem flip_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b ≤ R) (hj : j < n) :
    MoveCost n N (W*D) (fee n (b*D) 0) b (flipAt hn j) := by
  obtain ⟨a,_,flip⟩ := flipAt_mask hn hj
  intro p dp hp
  obtain ⟨r,h,s,_⟩ := grid_test fam l room dp hp
  have t := h.translate hn a
  have root := s.root hn.range_pos (xor_bits hn hn.range_pos a).1
  constructor
  · refine ⟨_,0,_,_,_,_,h,t,?_,by rw [root,add_zero],rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy,add_comm]
  · refine ⟨_,0,_,_,_,_,t,h,?_,by rw [root,add_zero],rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy,add_comm]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
