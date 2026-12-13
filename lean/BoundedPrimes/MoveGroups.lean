import BoundedPrimes.FourAlgebra

/-! The two inequalities for the entire four-shear group and the four boundary flips. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

theorem four_shears
    (data : ∀ i < 4, PayData N B c f (laneSum l P (lane i)) (laneSum l Q (lane i)))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i)) :
    MeanLE n N w (4*(a+a))
      (fun y => (16*posDot (f y) c (interior l P y) (interior l Q y) + 2*lanesN l P Q y) +
        (8*negDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionN T f y))
      (fun y => (16*negDot (f y) c (interior l P y) (interior l Q y) + 2*lanesP l P Q y) +
        (8*posDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionP T f y)) := by
  have e := quad_mean
    (P := fun i y => payP (f y) c (laneSum l P (lane i) y) (laneSum l Q (lane i) y) +
        (8*negDot (f y) c (laneSum l P (lane i) (T i y)) (laneSum l Q (lane i) (T i y)) +
        16*negNorm (f y) (f (T i y))))
    (Q := fun i y => payN (f y) c (laneSum l P (lane i) y) (laneSum l Q (lane i) y) +
        (8*posDot (f y) c (laneSum l P (lane i) (T i y)) (laneSum l Q (lane i) (T i y)) +
        16*posNorm (f y) (f (T i y))))
    (fun i hi => (data i hi).shear (moves i hi))
  simp only [four_add,lane_payP,lane_payN,four_scale,four_neg,four_pos] at e
  exact e

theorem four_boundary (hl : Brief (2 : V))
    (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q)
    (data : ∀ i < 4, PayData N B c f (P i) (Q i))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i))
    (odd : ∀ i < 4, ∀ y < N, P i (T i y) = Q i y ∧ Q i (T i y) = P i y) :
    MeanLE n N w (4*(a+a))
      (fun y => 16*posDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (minusSq P Q) y + 2*motionN T f y)
      (fun y => 16*negDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (plusSq P Q) y + 2*motionP T f y) := by
  have e := quad_mean
    (P := fun i y => 16*posDot (f y) c (P i y) (Q i y) + 8*negNorm (P i y) (Q i y) +
        2*negNorm (f y) (f (T i y)))
    (Q := fun i y => 16*negDot (f y) c (P i y) (Q i y) + 8*posNorm (P i y) (Q i y) +
        2*posNorm (f y) (f (T i y)))
    (fun i hi => (data i hi).flip (moves i hi) (odd i hi))
  have p := fun y => (plus_quad hl dp dq y).1
  have q := fun y => (plus_quad hl dp dq y).2
  simp only [four_add,four_scale,four_neg,four_pos,p,q,← quad_vector hl dp,← quad_vector hl dq] at e
  exact e

end FFL.FirstOrder.Arithmetic.BoundedPrimes
