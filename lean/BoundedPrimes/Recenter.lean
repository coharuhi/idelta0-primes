import BoundedPrimes.SquareMoves

/-! Recenter a square at the root of its own tree. The signed linear term is controlled using that very tree. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


theorem MeanTree.increase (d : MeanTree n N E f r) (le : E ≤ F) : MeanTree n N F f r :=
  ⟨d.graph,d.leaf,
    fun j hj y hy l hl u hu lo hi => (d.upper j hj y hy l hl u hu lo hi).trans
      (add_le_add_right (Arithmetic.mul_le_mul_left le) _),
    fun j hj y hy l hl u hu lo hi => (d.lower j hj y hy l hl u hu lo hi).trans
      (add_le_add_right (Arithmetic.mul_le_mul_left le) _)⟩

theorem MeanLE.inflate (d : MeanLE n N w a f g) (le : a ≤ b) : MeanLE n N w b f g := by
  obtain ⟨e,z,_,_,_,_,u,v,left,right,rfl⟩ := d
  refine ⟨_,z+(b-(z+n*(e+e))),_,_,_,_,u,v,left,
    right.trans (add_le_add_right le_self_add _),?_⟩
  exact (sub_add_self_of_le le).symm.trans (by ac_rfl)

noncomputable def centerFee (n w E b : V) := (2*b+2*b)*fee n (w*E) 0

theorem MeanTree.center (tree : MeanTree n N E f P) (w : V) (hc : c ≤ b) (hp : P n 0 ≤ b) :
    MeanLE n N w (centerFee n w E b)
      (fun y => posNorm (f y) (P n 0) + negNorm (f y) c)
      (fun y => negNorm (f y) (P n 0) + posNorm (f y) c) := by
  have t := tree.scale w
  have u := (constant_tree n N (w*P n 0)).increase (Arithmetic.zero_le (w*E))
  have left : MeanLE n N w (fee n (w*E) 0) f (fun _ => P n 0) :=
    ⟨_,0,_,_,_,_,t,u,fun y _ => (add_comm _ _).le,by simp,rfl⟩
  have right : MeanLE n N w (fee n (w*E) 0) (fun _ => P n 0) f :=
    ⟨_,0,_,_,_,_,u,t,fun y _ => (add_comm _ _).le,by simp,rfl⟩
  apply ((left.scale (2*c)).add (right.scale (2*P n 0))).inflate _ |>.weaken
  · intro y _
    apply le_of_balance (two_mul_le_add_sq c (P n 0))
    unfold posNorm negNorm
    grind only
  · unfold centerFee
    rw [add_mul]
    exact add_le_add (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hc))
      (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp))

noncomputable def stepFee (l b D W E : V) :=
  spectralError l b D W E + 32*motionCost (2*l) (2*l*b) D +
    512*centerFee (2*l) (W*D) (2*E) (2*b)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
