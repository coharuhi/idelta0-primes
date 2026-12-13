import BoundedPrimes.UniformGap

/-! The lazy-step identity reduces to Cauchy–Schwarz on the eight nonstationary neighbors. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

noncomputable def movedRow (T : V → V → V) (f : V → V) (y i : V) := f (T i y)
noncomputable def fourMoved (T : V → V → V) (f : V → V) (y : V) := fourSum (movedRow T f y)

def LazyStep (N : V) (T U : V → V → V) (f g : V → V) : Prop :=
  ∀ y < N, 16*g y = 8*f y + (fourMoved T f y + fourMoved U f y)

lemma LazyStep.scale (d : LazyStep N T U f g) (a : V) :
    LazyStep N T U (fun y => a*f y) (fun y => a*g y) := by
  intro y hy
  dsimp only
  unfold fourMoved
  have t (P : V → V → V) : fourSum (movedRow P (fun z => a*f z) y) = a*fourMoved P f y :=
    four_scale a (movedRow P f y)
  rw [t,t,mul_left_comm 16 a,d y hy]
  grind only

lemma pair_l2 (x y : V) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  apply le_of_balance (two_mul_le_add_sq x y)
  grind only

lemma pair_l2_join (hx : x^2 ≤ a*u) (hy : y^2 ≤ a*v) :
    (x+y)^2 ≤ (2*a)*(u+v) := by
  apply le_trans (pair_l2 x y)
  rw [mul_assoc,mul_add a]
  exact Arithmetic.mul_le_mul_left (add_le_add hx hy)

lemma four_l2 (p : V → V) :
    (fourSum p)^2 ≤ 4 * fourSum (fun i => (p i)^2) := by
  rw [show (4 : V) = 2*2 by grind]
  unfold fourSum
  exact pair_l2_join (pair_l2 _ _) (pair_l2 _ _)

lemma eight_l2 (p q : V → V) :
    (fourSum p+fourSum q)^2 ≤ 8*(fourSum (fun i => (p i)^2)+fourSum (fun i => (q i)^2)) := by
  rw [show (8 : V) = 2*4 by grind]
  exact pair_l2_join (four_l2 p) (four_l2 q)

noncomputable def centerP (c : V) (p : V → V) := fourSum (fun i => posNorm (p i) c)
noncomputable def centerN (c : V) (p : V → V) := fourSum (fun i => negNorm (p i) c)
noncomputable def moveP (x : V) (p : V → V) := fourSum (fun i => posNorm x (p i))
noncomputable def moveN (x : V) (p : V → V) := fourSum (fun i => negNorm x (p i))

lemma four_const (x : V) : fourSum (fun _ => x) = 4*x := by
  unfold fourSum
  grind only

lemma center_expand (c : V) (p : V → V) :
    centerP c p = fourSum (fun i => (p i)^2)+4*c^2 ∧ centerN c p = 2*fourSum p*c ∧
    moveP c p = 4*c^2+fourSum (fun i => (p i)^2) ∧ moveN c p = 2*c*fourSum p := by
  unfold centerP centerN moveP moveN posNorm negNorm
  rw [four_add,four_add,four_const,four_scale (2*c)]
  have e : fourSum (fun i => 2*p i*c) = 2*fourSum p*c := by
    unfold fourSum
    grind only
  exact ⟨rfl,e,rfl,rfl⟩

lemma move_nonneg (x : V) (p : V → V) : moveN x p ≤ moveP x p := by
  unfold moveP moveN fourSum
  exact add_le_add (add_le_add (two_mul_le_add_sq _ _) (two_mul_le_add_sq _ _))
    (add_le_add (two_mul_le_add_sq _ _) (two_mul_le_add_sq _ _))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
