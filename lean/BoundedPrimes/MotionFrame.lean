import BoundedPrimes.MoveGroups

/-! Supply the hypotheses for both groups directly from the reveal tree, the given function, and one threshold bound. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

structure MotionFrame (l N R D W b B c : V) (f : V → V) (P : V → V → V)
    : Prop extends RevealFrame (2*l) N R D W b P where
  length : 2 ≤ l
  df : DefinableBoundedFunction₁ f
  hf : ∀ y < N, f y ≤ B
  hc : c ≤ B
  single : b ≤ B
  many : (l-2)*b ≤ B
  brief : Brief (payBound B)
  space : payBound B * (2*l+1) ≤ R

noncomputable def shearFee (n B D : V) :=
  let E := payBound B*D
  fee n E (n*(n*(E+E)))

noncomputable def flipFee (n B D : V) := fee n (payBound B*D) 0

lemma RevealFrame.sibling_bound (h : RevealFrame n N R D W b P) :
    ∀ i < n, ∀ y < N, siblingValues h.power P i y ≤ b :=
  fun i hi y _ => h.bound i hi _ (flipAt_spec h.power i y).1

theorem MotionFrame.shear_group (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T) :
    let Q := siblingValues h.power P
    let a := shearFee (2*l) B D
    MeanLE (2*l) N (W*D) (4*(a+a))
      (fun y => (16*posDot (f y) c (interior l P y) (interior l Q y) + 2*lanesN l P Q y) +
        (8*negDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionN T f y))
      (fun y => (16*negDot (f y) c (interior l P y) (interior l Q y) + 2*lanesP l P Q y) +
        (8*posDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionP T f y)) := by
  have t := (interior_size h.power h.length).2
  have g := sibling_graph h.power h.graph
  apply four_shears (B := B)
  · intro i _
    exact ⟨h.df,lane_defined t h.graph _,lane_defined t g _,h.hc,h.hf,
      fun y hy => (lane_bound t h.graph (lane_range i) h.bound hy).trans h.many,
      fun y hy => (lane_bound t g (lane_range i) h.sibling_bound hy).trans h.many⟩
  · intro i _
    exact shear_cost h.family h.power h.brief h.space
      (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
      inferInstance (sh.shear i)

theorem MotionFrame.flip_group (h : MotionFrame l N R D W b B c f P) :
    let Q := siblingValues h.power P
    let a := flipFee (2*l) B D
    MeanLE (2*l) N (W*D) (4*(a+a))
      (fun y => 16*posDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (minusSq P Q) y + 2*motionN (flipAt h.power) f y)
      (fun y => 16*negDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (plusSq P Q) y + 2*motionP (flipAt h.power) f y) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition h.length)
  have room : payBound B ≤ R := by
    have e := h.space
    rw [mul_add,mul_one] at e
    exact le_add_self.trans e
  apply four_boundary (B := B) (interior_size h.power h.length).1 h.graph
    (sibling_graph h.power h.graph)
  · intro i hi
    have lt := hi.trans_le k
    exact ⟨h.df,matrix_row h.graph i,matrix_row (sibling_graph h.power h.graph) i,h.hc,h.hf,
      fun y hy => (h.bound i lt y hy).trans h.single,
      fun y hy => (h.sibling_bound i lt y hy).trans h.single⟩
  · exact fun i hi => flip_cost h.family h.power h.brief room (hi.trans_le k)
  · intro i hi y hy
    have lt := hi.trans_le k
    have e := (h.suffix.reveal h.power lt).odd y hy _ (flipAt_spec h.power i y).1
      (flipAt_axis h.power lt y)
    exact ⟨e.2.symm,e.1.symm⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
