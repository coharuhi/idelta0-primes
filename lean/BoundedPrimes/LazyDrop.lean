import BoundedPrimes.LazyAlgebra

/-! Use the eight identity copies to pay for the move energy and apply the gap at coefficient eight. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

lemma lazy_drop (x y c : V) (p q : V → V) (step : 16*y = 8*x+(fourSum p+fourSum q)) :
    (512*posNorm y c + 510*negNorm x c) +
      (2*negNorm x c + (16*moveP x p + 2*moveP x q) +
        32*((centerN c p+4*posNorm x c)+(centerN c q+4*posNorm x c))) ≤
    (512*negNorm y c + 510*posNorm x c) +
      (2*posNorm x c + (16*moveN x p + 2*moveN x q) +
        32*((centerP c p+4*negNorm x c)+(centerP c q+4*negNorm x c))) := by
  have lp : 512*posNorm y c = 2*posNorm (16*y) (16*c) := by unfold posNorm; grind only
  have ln : 512*negNorm y c = 2*negNorm (16*y) (16*c) := by unfold negNorm; grind only
  have d : 2*(fourSum p+fourSum q)^2 ≤
      2*(8*(fourSum (fun i => (p i)^2)+fourSum (fun i => (q i)^2))) :=
    Arithmetic.mul_le_mul_left (eight_l2 p q)
  have f : 14*moveN x q ≤ 14*moveP x q :=
    Arithmetic.mul_le_mul_left (move_nonneg x q)
  rw [lp,ln,step]
  apply le_of_balance (add_le_add d f)
  obtain ⟨ap,an,_,_⟩ := center_expand c p
  obtain ⟨bp,bn,_,_⟩ := center_expand c q
  obtain ⟨_,_,gp,gn⟩ := center_expand x p
  obtain ⟨_,_,hp,hn⟩ := center_expand x q
  rw [ap,an,bp,bn,gp,gn,hp,hn]
  unfold posNorm negNorm
  grind only

def PreservesSquare (n N w a c : V) (f : V → V) (T : V → V → V) : Prop :=
  MeanLE n N w a
    (fun y => centerP c (movedRow T f y) + 4*negNorm (f y) c)
    (fun y => centerN c (movedRow T f y) + 4*posNorm (f y) c)

theorem lazy_contract (hn : Exponential n N) (step : LazyStep N T (flipAt hn) f g)
    (gap : MeanLE n N w E
      (fun y => 2*posNorm (f y) c + dirN hn T f y)
      (fun y => 2*negNorm (f y) c + dirP hn T f y))
    (sh : PreservesSquare n N w a c f T) (fl : PreservesSquare n N w b c f (flipAt hn)) :
    MeanLE n N w (E+32*(a+b))
      (fun y => 512*posNorm (g y) c + 510*negNorm (f y) c)
      (fun y => 512*negNorm (g y) c + 510*posNorm (f y) c) := by
  unfold PreservesSquare at sh fl
  apply (gap.add ((sh.add fl).scale 32)).weaken
  intro y hy
  exact lazy_drop (f y) (g y) c (movedRow T f y) (movedRow (flipAt hn) f y) (step y hy)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
