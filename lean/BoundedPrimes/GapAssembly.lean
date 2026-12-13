import BoundedPrimes.NormCosts

/-! Insert both norm bounds, use nonnegativity on the boundary, and return to the full square. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def assemblyFee (l b B D : V) :=
  let a := normFee (2*l) (l-2) b D
  motionCost (2*l) B D + 2*(a+a) + 4*pullFee l b D

noncomputable def gapFee (l b B D : V) :=
  assemblyFee l b B D + 10*normFee (2*l) (2*l) b D

lemma diag_positive {m : V} (hk : Brief m) (dp : DefinableBoundedFunction₂ P)
    (dq : DefinableBoundedFunction₂ Q) (y : V) :
    vectorSum m (minusSq P Q) y ≤ vectorSum m (plusSq P Q) y := by
  obtain ⟨p,q⟩ := square_graphs dp dq
  apply hk.compare (matrix_row (matrix_flip q) y) (matrix_row (matrix_flip p) y)
  intro i _
  unfold plusSq minusSq
  exact le_of_balance (two_mul_le_add_sq (P i y) (Q i y)) (by grind)

theorem MotionFrame.diagonal (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (assemblyFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*interior l (minusSq P Q) y + 8*vectorSum 4 (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*interior l (plusSq P Q) y + 8*vectorSum 4 (plusSq P Q) y + dirP h.power T f y) := by
  apply (((h.combined sh).add (h.lanes_le.scale 2)).add
    ((h.pull_le sh room space).scale 4)).weaken
  intro y _
  exact le_of_eq (by grind only)

theorem MotionFrame.full_diagonal (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (assemblyFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*vectorSum (2*l) (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*vectorSum (2*l) (plusSq P Q) y + dirP h.power T f y) := by
  apply (h.diagonal sh room space).weaken
  intro y _
  have g := sibling_graph h.power h.graph
  obtain ⟨p,q⟩ := square_graphs h.graph g
  have two := (interior_size h.power h.length).1
  have small : Brief (4 : V) := by rw [show (4 : V) = 2*2 by grind]; exact two.mul two
  have pos := diag_positive small h.graph g y
  rw [split_reveals h.power h.length p,split_reveals h.power h.length q]
  apply le_of_balance (add_le_add pos pos)
  grind only

theorem MotionFrame.full_energy (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (gapFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*negNorm (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*posNorm (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + dirP h.power T f y) := by
  apply ((h.full_diagonal sh room space).add ((h.initial le_rfl).lower.scale 10)).weaken
  intro y _
  exact le_of_eq (by grind only)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
