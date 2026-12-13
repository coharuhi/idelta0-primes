import BoundedPrimes.MotionFrame

/-! Combine both groups before estimating cross terms. The full signed reveal sum occurs with a single coefficient. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def dirP (hn : Exponential n N) (T : V → V → V) (f : V → V) (y : V) :=
  16*motionP T f y + 2*motionP (flipAt hn) f y

noncomputable def dirN (hn : Exponential n N) (T : V → V → V) (f : V → V) (y : V) :=
  16*motionN T f y + 2*motionN (flipAt hn) f y

noncomputable def motionCost (n B D : V) :=
  4*(shearFee n B D+shearFee n B D)+4*(flipFee n B D+flipFee n B D)

theorem MotionFrame.combined (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (motionCost (2*l) B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        (2*lanesN l P Q y + 4*negNorm (pull l T P y) (pull l T Q y)) +
        8*vectorSum 4 (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        (2*lanesP l P Q y + 4*posNorm (pull l T P y) (pull l T Q y)) +
        8*vectorSum 4 (plusSq P Q) y + dirP h.power T f y) := by
  apply ((h.shear_group sh).add h.flip_group).weaken
  intro y hy
  rw [split_reveals h.power h.length h.graph,
    split_reveals h.power h.length (sibling_graph h.power h.graph)]
  apply le_of_balance (full_square (f y) c (pull l T P y) (pull l T (siblingValues h.power P) y))
  unfold posDot negDot dirP dirN
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
