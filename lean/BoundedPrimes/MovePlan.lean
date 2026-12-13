import BoundedPrimes.MoveCapacity

/-! Lift any prescribed pair of operands, allowing a shear or boundary flip on either lane. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

structure MovePlan (P Q : V → V → V) : Prop where
  left : DefinableBoundedFunction₂ P
  right : DefinableBoundedFunction₂ Q
  first : ∀ i, Operand (P i)
  second : ∀ i, Operand (Q i)

noncomputable def movePair (K : V) (P Q : V → V → V) (i x : V) :=
  fieldAdd K (x%K) (P i (x/K)) + K*fieldAdd K (x/K) (Q i (x%K))

def MoveStep (K k L : V) (P Q : V → V → V) (i x y : V) : Prop :=
  i < L ∧ DegreeRoom K k i x ∧ y = movePair K P Q i x

lemma MovePlan.step_defined (plan : MovePlan P Q) (K k L : V) :
    𝚺ᴬ₀.DefinableRel₃ (MoveStep K k L P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := plan.left.1
  have := plan.left.2
  have := plan.right.1
  have := plan.right.2
  have := (field_add_defined (V := V)).1
  have := (field_add_defined (V := V)).2
  unfold MoveStep movePair
  definability

theorem MovePlan.successor (plan : MovePlan P Q) (R : ColumnRoom n p w K h S r m)
    (fit : k+2*L ≤ n) (hi : i < L) (deg : DegreeRoom K k i x) :
    movePair K P Q i x < K*K ∧ DegreeRoom K k (i+1) (movePair K P Q i x) := by
  obtain ⟨B,_,hb,hx,hy⟩ := deg
  have bound := R.capacity_step fit hi hb
  have top := (double_le B).trans (double_le _)
  have first := (plan.first i).bound hy
  have second := (plan.second i).bound hx
  have lo := hx.trans_le top
  have up := hy.trans_le top
  have a : fieldAdd K (x%K) (P i (x/K)) < 2*(2*B) := by
    rw [xor_narrow R.hk (next_degree hb) bound lo first]
    exact (field_add_spec (next_degree hb) lo _).1
  have b : fieldAdd K (x/K) (Q i (x%K)) < 2*(2*B) := by
    rw [xor_narrow R.hk (next_degree hb) bound up second]
    exact (field_add_spec (next_degree hb) up _).1
  refine ⟨pack_lt (a.trans_le bound) (b.trans_le bound),_,bound,next_degree hb,?_⟩
  unfold movePair
  rw [low_pack (a.trans_le bound),high_pack (a.trans_le bound)]
  exact ⟨a,b⟩

lemma ColumnRoom.double_room (R : ColumnRoom n p w K h S r m)
    (fit : k+2*L ≤ n) (hi : i < L) (deg : DegreeRoom K k i x) :
    2*(2*(x%K)) < K ∧ 2*(2*(x/K)) < K := by
  obtain ⟨B,_,hb,hx,hy⟩ := deg
  have bound := R.capacity_step fit hi hb
  exact ⟨(mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hx zero_lt_two) zero_lt_two).trans_le bound,
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy zero_lt_two) zero_lt_two).trans_le bound⟩

theorem MovePlan.respects (plan : MovePlan P Q) (R : ColumnRoom n p w K h S r m)
    (F : WordField p) (fit : k+2*L ≤ n) :
    Respects F w K h S (MoveStep K k L P Q) := by
  rintro t ht i x x' y y' ⟨hi,dx,rfl⟩ ⟨_,dx',rfl⟩ ⟨u,v⟩
  obtain ⟨hx,hy⟩ := R.double_room fit hi dx
  obtain ⟨hx',hy'⟩ := R.double_room fit hi dx'
  have a := (plan.first i).congr R.toColumnSpace ht hy hy' v
  have b := (plan.second i).congr R.toColumnSpace ht hx hx' u
  have lo := mod_lt x R.hk.range_pos
  have lo' := mod_lt x' R.hk.range_pos
  have aa := (field_add_spec R.hk lo (P i (x/K))).1
  have aa' := (field_add_spec R.hk lo' (P i (x'/K))).1
  have top (z : V) : z ≤ 2*(2*z) := (double_le z).trans (double_le _)
  unfold PairMatch movePair
  rw [low_pack aa,high_pack aa,low_pack aa',high_pack aa']
  exact ⟨R.same_sum ht lo lo' u a,
    R.same_sum ht ((top _).trans_lt hy) ((top _).trans_lt hy') v b⟩

theorem MovePlan.iterate (plan : MovePlan P Q) (R : ColumnRoom n p w K h S r m)
    (F : WordField p) (fit : k+2*L ≤ n) :
    LongIteration K L (DegreeRoom K k) (MoveStep K k L P Q)
      (LongRun F w K h S r m (MoveStep K k L P Q)) := by
  have small : L ≤ n := (double_le L).trans (le_add_self.trans fit)
  apply R.transfer small inferInstance (plan.step_defined K k L) (plan.respects R F fit)
  intro i hi y _ dy
  have u := plan.successor R fit hi dy
  exact ⟨_,u.1,u.2,hi,dy,rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
