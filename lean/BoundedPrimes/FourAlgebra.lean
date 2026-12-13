import BoundedPrimes.FourMoves

/-! Expand the changes of variables for a group of four moves before applying the square estimates. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

lemma four_add (p q : V → V) :
    fourSum (fun i => p i+q i) = fourSum p+fourSum q := by
  unfold fourSum
  dsimp only
  ac_rfl

lemma four_scale (t : V) (p : V → V) :
    fourSum (fun i => t*p i) = t*fourSum p := by simp only [fourSum,mul_add]

lemma four_pos (x c : V) (p q : V → V) :
    fourSum (fun i => posDot x c (p i) (q i)) = posDot x c (fourSum p) (fourSum q) := by
  unfold posDot
  rw [four_add,four_scale,four_scale]

lemma four_neg (x c : V) (p q : V → V) :
    fourSum (fun i => negDot x c (p i) (q i)) = negDot x c (fourSum p) (fourSum q) := by
  unfold negDot
  rw [four_add,four_scale,four_scale]

lemma lane_payP (l x c : V) (P Q : V → V → V) (y : V) :
    fourSum (fun i => payP x c (laneSum l P (lane i) y) (laneSum l Q (lane i) y)) =
    16*posDot x c (interior l P y) (interior l Q y) + 2*lanesN l P Q y := by
  rw [lane_quad (fun i => payP x c (laneSum l P i y) (laneSum l Q i y))]
  unfold payP posDot interior lanesN
  grind

lemma lane_payN (l x c : V) (P Q : V → V → V) (y : V) :
    fourSum (fun i => payN x c (laneSum l P (lane i) y) (laneSum l Q (lane i) y)) =
    16*negDot x c (interior l P y) (interior l Q y) + 2*lanesP l P Q y := by
  rw [lane_quad (fun i => payN x c (laneSum l P i y) (laneSum l Q i y))]
  unfold payN negDot interior lanesP
  grind

lemma plus_quad (hl : Brief (2 : V)) (dp : DefinableBoundedFunction₂ P)
    (dq : DefinableBoundedFunction₂ Q) (y : V) :
    fourSum (fun i => posNorm (P i y) (Q i y)) = vectorSum 4 (plusSq P Q) y ∧
    fourSum (fun i => negNorm (P i y) (Q i y)) = vectorSum 4 (minusSq P Q) y := by
  obtain ⟨p,q⟩ := square_graphs dp dq
  rw [quad_vector hl p,quad_vector hl q]
  constructor
  · simp only [posNorm,plusSq,sq]
  · apply congrArg fourSum
    funext i
    unfold negNorm minusSq
    grind

end FFL.FirstOrder.Arithmetic.BoundedPrimes
