import BoundedPrimes.PayForms

/-! Use the same four indices for both groups of moves. The order groups equal lanes. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {l B : V}

variable {P Q : V → V → V}

noncomputable def fourSum (g : V → V) :=
  (g (shearCode 0 0)+g (shearCode 0 1)) + (g (shearCode 1 0)+g (shearCode 1 1))

lemma four_code {i : V} (hi : i < 2) (hj : j < 2) : shearCode i j < 4 :=
  (pack_lt hi hj).trans_eq (by grind)

theorem quad_mean (d : ∀ i < 4, MeanLE n N w a (P i) (Q i)) :
    MeanLE n N w (4*a) (fun y => fourSum fun i => P i y) (fun y => fourSum fun i => Q i y) := by
  rw [show 4*a = (a+a)+(a+a) by grind]
  exact ((d _ (four_code zero_lt_two zero_lt_two)).add (d _ (four_code zero_lt_two one_lt_two))).add
    ((d _ (four_code one_lt_two zero_lt_two)).add (d _ (four_code one_lt_two one_lt_two)))

theorem quad_total (l : Brief (2 : V)) (dg : DefinableBoundedFunction₁ g) : total 4 g = fourSum g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  have dm : DefinableBoundedFunction₂ (fun i j => g (j+2*i)) := by definability
  have dr (m : V) : DefinableBoundedFunction₁ (fun x => g (m+2*x)) := by definability
  rw [show (4 : V) = 2*2 by grind,l.pack l dg,two_columns l dm _ l,
    two_total l (dr 0),two_total l (dr 1)]
  rfl

lemma quad_vector (l : Brief (2 : V)) (d : DefinableBoundedFunction₂ P) (y : V) :
    vectorSum 4 P y = fourSum (fun i => P i y) :=
  quad_total l (matrix_row (matrix_flip d) y)

noncomputable def motionP (T : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i => posNorm (f y) (f (T i y)))

noncomputable def motionN (T : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i => negNorm (f y) (f (T i y)))

noncomputable def lanesP (l : V) (P Q : V → V → V) (y : V) :=
  posNorm (laneSum l P 0 y) (laneSum l Q 0 y) + posNorm (laneSum l P 1 y) (laneSum l Q 1 y)

noncomputable def lanesN (l : V) (P Q : V → V → V) (y : V) :=
  negNorm (laneSum l P 0 y) (laneSum l Q 0 y) + negNorm (laneSum l P 1 y) (laneSum l Q 1 y)

noncomputable def pull (l : V) (T P : V → V → V) (y : V) :=
  fourSum (fun i => laneSum l P (lane i) (T i y))

lemma lane_quad (g : V → V) : fourSum (fun i => g (lane i)) = 2*(g 0+g 1) := by
  unfold fourSum shearCode lane
  dsimp only
  rw [low_pack (V := V) zero_lt_two,low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two,low_pack (V := V) one_lt_two]
  grind

lemma ShiftFamily.pull_eq {T : V → V → V} (h : ShiftFamily l N T)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (d : DefinableBoundedFunction₂ P) (hy : y < N) :
    vectorSum (shiftLength l) (moved l T P) y = pull l T P y := by
  rw [h.moved_total hn hl hy d]
  unfold pull fourSum lane shearCode
  dsimp only
  rw [low_pack (V := V) zero_lt_two,low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two,low_pack (V := V) one_lt_two]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
