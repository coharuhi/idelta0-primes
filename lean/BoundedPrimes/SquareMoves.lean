import BoundedPrimes.LazyDrop

/-! Apply move invariance to centered squares on the same grid as the gap calculation. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

theorem preserve_square (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i))
    (df : DefinableBoundedFunction₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    PreservesSquare n N w (4*(a+a)) c f T := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dp : DefinableBoundedFunction₁ (fun y => posNorm (f y) c) := by
    unfold posNorm
    simp only [sq]
    definability
  have dq : DefinableBoundedFunction₁ (fun y => negNorm (f y) c) := by unfold negNorm; definability
  have pos (y : V) (hy : y < N) : posNorm (f y) c ≤ payBound B := by
    unfold posNorm payBound
    rw [sq,sq]
    exact (add_le_add (times_le (hf y hy) (hf y hy)) (times_le hc hc)).trans le_add_self
  have neg (y : V) (hy : y < N) : negNorm (f y) c ≤ payBound B :=
    (two_mul_le_add_sq _ _).trans (pos y hy)
  have e := quad_mean
    (P := fun i y => posNorm (f (T i y)) c + negNorm (f y) c)
    (Q := fun i y => posNorm (f y) c + negNorm (f (T i y)) c)
    (fun i hi => ((moves i hi _ dp pos).2.add (moves i hi _ dq neg).1))
  simp only [four_add,four_const] at e
  apply e.weaken
  intro y _
  unfold centerP centerN movedRow
  exact le_of_eq (by grind only)

theorem shift_square (hn : Exponential (2*l) N) (sh : ShiftFamily l N T)
    (fam : TestSupply (2*l) N R D W) (short : Brief (payBound B))
    (space : payBound B*(2*l+1) ≤ R)
    (df : DefinableBoundedFunction₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    let a := shearFee (2*l) B D
    PreservesSquare (2*l) N (W*D) (4*(a+a)) c f T := by
  apply preserve_square _ df hf hc
  intro i _
  exact shear_cost fam hn short space
    (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
    inferInstance (sh.shear i)

theorem flip_square_mean (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W) (short : Brief (payBound B))
    (space : payBound B ≤ R)
    (df : DefinableBoundedFunction₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    let a := flipFee (2*l) B D
    PreservesSquare (2*l) N (W*D) (4*(a+a)) c f (flipAt hn) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition hl)
  exact preserve_square (fun _ hi => flip_cost fam hn short space (hi.trans_le k)) df hf hc

end FFL.FirstOrder.Arithmetic.BoundedPrimes
