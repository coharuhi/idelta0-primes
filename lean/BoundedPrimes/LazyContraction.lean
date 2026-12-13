import BoundedPrimes.Recenter

/-! One lazy step contracts the square around the next root by 255/256, with all propagation charged. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


theorem lazy_contraction (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W)
    (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (next : MeanTree (2*l) N E g Q) (cq : Q (2*l) 0 ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) (sh : ShiftFamily l N T)
    (step : LazyStep N T (flipAt hn) f g) :
    MeanLE (2*l) N (W*D) (stepFee l b D W E)
      (fun y => 512*posNorm (2*(g y)) (2*Q (2*l) 0) + 510*negNorm (2*(f y)) (2*P (2*l) 0))
      (fun y => 512*negNorm (2*(g y)) (2*Q (2*l) 0) + 510*posNorm (2*(f y)) (2*P (2*l) 0)) := by
  have h := tree.motion_frame suf hn hl fam small cap space
  have fs : LazyStep N T (flipAt hn) (P 0) (Q 0) := by
    intro y hy
    have z (i : V) := tree.leaf _ (sh.shear i y hy).1
    have s (i : V) := tree.leaf _ (flipAt_spec hn i y).1
    simpa only [fourMoved,movedRow,fourSum,tree.leaf y hy,next.leaf y hy,z,s] using step y hy
  have near (y : V) (hy : y < N) : ¬ Apart (2*l*(2*E))
      (vectorSum (2*l) P y + 2*P (2*l) 0)
      (vectorSum (2*l) (siblingValues hn P) y + 2*P 0 y) := by
    rw [tree.leaf y hy]
    exact tree.telescope suf hn hy
  have gap := h.gap sh ((test_room (motion_size hl).2.2).trans (pay_space hl space).1)
    (pay_space hl space).2 near
  have a := shift_square hn sh fam h.brief space h.df h.hf h.hc
  have d := flip_square_mean hn hl fam h.brief (pay_space hl space).1 h.df h.hf h.hc
  have k := lazy_contract hn (fs.scale 2) gap a d
  have c := (next.scale 2).center (W*D) (c := 2*P (2*l) 0) (b := 2*b)
    (Arithmetic.mul_le_mul_left (cap _ le_rfl _ hn.range_pos)) (Arithmetic.mul_le_mul_left cq)
  apply (k.add (c.scale 512)).weaken
  intro y hy
  simp only [tree.leaf y hy,next.leaf y hy]
  exact le_of_eq (by grind only)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
