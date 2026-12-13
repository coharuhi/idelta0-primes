import BoundedPrimes.CombinedMoves

/-! The independent errors for the shifted square, the two lane squares and the original square. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def normFee (n k b D : V) :=
  let E := (b*b+b*b)*D
  fee n (squareLoss k E) (crossLoss n k E)

noncomputable def pullFee (l b D : V) :=
  let k := shiftLength l
  let E := (b*b+b*b)*D
  let J := (l-2)*(b*b+b*b)*D
  let cost := 4*(2*l*(2*l*(J+J))) + 2*l*(4*J+k*E)
  fee (2*l) (k*k*E+4*J) (cost+crossLoss (2*l) k E+cost)

theorem MotionFrame.pull_le (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (pullFee l b D)
      (fun y => posNorm (pull l T P y) (pull l T Q y) + 2*interior l (minusSq P Q) y)
      (fun y => negNorm (pull l T P y) (pull l T Q y) + 2*interior l (plusSq P Q) y) := by
  obtain ⟨_,_,_,_,ha,hs,ht,hu,sa,ss,st,su,eq⟩ :=
    sh.interior_energy h.power h.length h.suffix h.graph h.bound h.family h.small room space
  apply Compared.mean_le
  apply Compared.congr ⟨_,_,ha.add hu,hs.add ht,sa.add su,ss.add st,eq⟩
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy,sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W*D) (posNorm _ _)]
    rfl
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy,sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W*D) (negNorm _ _)]
    rfl

theorem NormIdentity.upper (d : NormIdentity n N E a w f g p q) :
    MeanLE n N w (fee n E a) (fun y => posNorm (f y) (g y)+q y)
      (fun y => negNorm (f y) (g y)+p y) := Compared.mean_le d

theorem NormIdentity.lower (d : NormIdentity n N E a w f g p q) :
    MeanLE n N w (fee n E a) (fun y => negNorm (f y) (g y)+p y)
      (fun y => posNorm (f y) (g y)+q y) := Compared.mean_le (Compared.reverse d)

theorem MotionFrame.lanes_le (h : MotionFrame l N R D W b B c f P) :
    let Q := siblingValues h.power P
    let a := normFee (2*l) (l-2) b D
    MeanLE (2*l) N (W*D) (a+a)
      (fun y => lanesP l P Q y + interior l (minusSq P Q) y)
      (fun y => lanesN l P Q y + interior l (plusSq P Q) y) := by
  apply ((h.lane_norm zero_lt_two).upper.add (h.lane_norm one_lt_two).upper).weaken
  intro y _
  unfold lanesP lanesN interior
  dsimp only
  exact le_of_eq (by ac_rfl)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
