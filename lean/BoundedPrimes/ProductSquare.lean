import BoundedPrimes.WalkCounting

/-! Center both walk outputs at their own roots, keeping the component trees and both linear errors. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

lemma root_pospart (x y : V) : x ≤ y+(x-y) := by
  rcases le_total x y with h | h
  · exact h.trans le_self_add
  · rw [add_comm,sub_add_self_of_le h]

theorem square_mean_le (p₁ : MeanTree n N F (fun y => w*f y) P)
    (p₂ : MeanTree n N F (fun y => w*g y) Q) :
    MeanLE n N w (fee n F (P n 0-Q n 0)) f g :=
  ⟨_,_,_,_,_,_,p₁,p₂,fun _ _ => (add_comm _ _).le,root_pospart _ _,rfl⟩

theorem linear_mean_le (tree : MeanTree n N E f P) (w : V) :
    MeanLE n N w (fee n (w*E) 0) f (fun _ => P n 0) :=
  ⟨_,0,_,_,_,_,tree.scale w,(constant_tree n N (w*P n 0)).increase (Arithmetic.zero_le (w*E)),
    fun _ _ => (add_comm _ _).le,by simp,rfl⟩

lemma product_square (x y u v : V) :
    8*x*y + (negNorm (2*x) (2*u) + negNorm (2*y) (2*v) + 8*v*u + 8*u*v) ≤
    8*u*v + (posNorm (2*x) (2*u) + posNorm (2*y) (2*v) + 8*v*x + 8*u*y) := by
  apply square_transfer (2*x+2*v) (2*y+2*u)
  unfold posNorm negNorm
  grind only

noncomputable def pairFee (n w E F B u v : V) :=
  fee n F u + fee n F v + 8*B*fee n (w*E) 0 + 8*B*fee n (w*E) 0

theorem product_mean_le (t : MeanTree n N E f P) (s : MeanTree n N E g Q)
    (hp : P n 0 ≤ B) (hq : Q n 0 ≤ B)
    (p₁ : MeanLE n N w (fee n F u)
      (fun y => posNorm (2*f y) (2*P n 0)) (fun y => negNorm (2*f y) (2*P n 0)))
    (p₂ : MeanLE n N w (fee n F v)
      (fun y => posNorm (2*g y) (2*Q n 0)) (fun y => negNorm (2*g y) (2*Q n 0))) :
    MeanLE n N w (pairFee n w E F B u v)
      (fun y => 8*f y*g y) (fun _ => 8*P n 0*Q n 0) := by
  have x := ((linear_mean_le t w).scale (8*Q n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hq) :
      8*Q n 0*fee n (w*E) 0 ≤ 8*B*fee n (w*E) 0)
  have y := ((linear_mean_le s w).scale (8*P n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp) :
      8*P n 0*fee n (w*E) 0 ≤ 8*B*fee n (w*E) 0)
  apply (((p₁.add p₂).add x).add y).weaken
  exact fun _ _ => product_square _ _ _ _

end FFL.FirstOrder.Arithmetic.BoundedPrimes
