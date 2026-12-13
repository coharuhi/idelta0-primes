import BoundedPrimes.GapResidual

/-! The variance comparison after cancellation. Both groups use the same coefficient for the centered test. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

theorem MotionFrame.gap (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R)
    (near : ∀ y < N, ¬ Apart E (vectorSum (2*l) P y+c)
      (vectorSum (2*l) (siblingValues h.power P) y+f y)) :
    MeanLE (2*l) N (W*D) (gapFee l b B D+W*D*residual B E)
      (fun y => 2*posNorm (f y) c + dirN h.power T f y)
      (fun y => 2*negNorm (f y) c + dirP h.power T f y) := by
  apply (h.full_energy sh room space).allowance
  intro y hy
  apply le_of_balance (telescope_residual (h.hf y hy) h.hc (near y hy))
  ac_rfl

lemma payBound_short (t : Brief (2 : V)) (s : Brief B) : Brief (payBound B) := by
  have two : Brief (B*B+B*B) := by rw [← two_mul]; exact t.mul (s.mul s)
  have m : (8 : V)+1 ≤ 2*2*(2*2) := by
    exact le_of_eq_of_le (by grind only : (8 : V)+1 = 9)
      (show (9 : V) ≤ 2*2*(2*2) from
        le_self_add.trans_eq (show (9 : V)+7 = 2*2*(2*2) by grind))
  unfold payBound
  rw [show 8*(B*B+B*B)+(B*B+B*B) = (8+1)*(B*B+B*B) by grind]
  exact (((t.mul t).mul (t.mul t)).mono m).mul two

lemma test_room {m : V} (hm : m ≤ 2*n) :
    (b*b+b*b)*(m*m) ≤ payBound (n*b) := by
  have lt : (b*b+b*b)*(m*m) ≤ (b*b+b*b)*(2*n*(2*n)) :=
    Arithmetic.mul_le_mul_left (times_le hm hm)
  apply le_trans lt
  exact le_self_add.trans_eq (show (b*b+b*b)*(2*n*(2*n)) + 5*(n*b*(n*b)+n*b*(n*b))
      = payBound (n*b) by unfold payBound; grind)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
