import BoundedPrimes.Represents

/-! A Lagrange numerator along a quadratic curve costs at most two degrees. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h n a b c x y z u v t i d : V}


variable {F : WordField p} {f : V → V}

lemma PolyRep.range (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (ht : t < p) : f t < p := by
  obtain ⟨_,_,_,val⟩ := r
  obtain ⟨q,_,_,e⟩ := val t ht
  exact e ▸ slot_lt R.hp q (h+1)

lemma WordField.factor_step (F : WordField p) (ha : a < p) (ht : t < p)
    (hb : b < p) (hx : x < p) :
    fieldAdd p (F.mul a x) (F.mul t (F.mul b x)) = F.mul (fieldAdd p a (F.mul t b)) x := by
  have e := congrArg Subtype.val
    (F.algebra.dist' ⟨a,ha⟩ (F.closed.times ⟨t,ht⟩ ⟨b,hb⟩) ⟨x,hx⟩)
  rw [← F.associate ht hb hx]
  exact e.symm

theorem PolyRep.curve (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d+2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) :
    PolyRep F w K h (d+2) (fun t => F.mul (F.curve y t a b) (f t)) := by
  have lim : d+1+1 ≤ h := by rwa [add_assoc, one_add_one_eq_two]
  have lt := succ_le_iff_lt.mp lim
  have le : d ≤ d+1 := le_self_add
  have inner := ((r.scale R ha).weaken le).add
    ((r.scale R hb).shift R (lt_of_le_of_lt le lt)) R
  have outer := ((r.scale R hy).weaken (show d ≤ d+1+1 from le.trans le_self_add)).add
    (inner.shift R lt) R
  rw [← one_add_one_eq_two, ← add_assoc]
  apply outer.congr
  intro t ht
  have hx := r.range R ht
  rw [F.factor_step ha ht hb hx, F.factor_step hy ht
    (F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)) hx]
  rfl

theorem PolyRep.factor (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d+2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) (hc : c < p) :
    PolyRep F w K h (d+2) (fun t => F.mul (fieldAdd p (F.curve y t a b) c) (f t)) := by
  apply ((r.curve R hd hy ha hb).add ((r.scale R hc).weaken le_self_add) R).congr
  intro t ht
  exact congrArg Subtype.val (F.algebra.dist' ⟨_,F.curve_lt hy ht ha hb⟩
    ⟨c,hc⟩ ⟨_,r.range R ht⟩).symm

end FFL.FirstOrder.Arithmetic.BoundedPrimes
