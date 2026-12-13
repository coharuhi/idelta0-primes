import BoundedPrimes.OmittedIndex
import BoundedPrimes.UniformBlock

/-! A normalized linear factor. Both special values and its action on curve polynomials are exact. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}


noncomputable def lagStep (F : WordField p) (j l x u : V) :=
  F.mul (F.inv (fieldAdd p j l)) (F.mul (fieldAdd p x l) u)

lemma lag_lt (F : WordField p) (j : V) (hl : l < p) (hx : x < p) (hu : u < p) :
    lagStep F j l x u < p :=
  F.closed.mul_lt _ (F.inv_lt _) _ (F.closed.mul_lt _ (F.closed.add_lt _ hx _ hl) _ hu)

lemma lag_keep (F : WordField p) (hj : j < p) (hl : l < p) (ne : l ≠ j) (hu : u < p) :
    lagStep F j l j u = u := by
  have pos : fieldAdd p j l ≠ 0 := fun e => F.algebra.sum_ne (a := ⟨j,hj⟩) (b := ⟨l,hl⟩)
    (fun z => ne (congrArg Subtype.val z.symm)) (Subtype.ext e)
  have lt := F.closed.add_lt _ hj _ hl
  rw [lagStep, ← F.associate (F.inv_lt _) lt hu, F.times_comm (F.inv_lt _) lt,
    F.mul_inv lt pos, F.one_mul hu]

lemma lag_hit (F : WordField p) (j : V) (hl : l < p) (hu : u < p) :
    lagStep F j l l u = 0 := by
  rw [lagStep, F.add_self hl, F.zero_mul hu, F.mul_zero (F.inv_lt _)]

lemma lag_zero (F : WordField p) (j : V) (hl : l < p) (hx : x < p) :
    lagStep F j l x 0 = 0 := by
  rw [lagStep, F.mul_zero (F.closed.add_lt _ hx _ hl), F.mul_zero (F.inv_lt _)]

lemma PolyRep.lagrange {f : V → V} (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d+2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) (hl : l < p) (j : V) :
    PolyRep F w K h (d+2) (fun t => lagStep F j l (F.curve y t a b) (f t)) :=
  (r.factor R hd hy ha hb hl).scale R (F.inv_lt _)

structure GridRoom (p w K h s : V) : Prop extends PolySpace p w K h where
  positive : 0 < s
  below : s < p
  width : s ≤ h+1

lemma GridRoom.block (R : GridRoom p w K h s) (hi : i ≤ s) :
    ∃ B, Exponential (w*i) B := by
  obtain ⟨B,_,e⟩ := place_exists R.hk (hi.trans R.width)
  exact ⟨B,e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
