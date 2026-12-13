import BoundedPrimes.HornerShift
import BoundedPrimes.SlotFormula

/-! Polynomial representation with a common capacity h+1 and a variable degree allowance d. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h n a b c x y z u v t i d : V}


def PolyRep (F : WordField p) (w K h d : V) (f : V → V) : Prop :=
  ∃ a < K, (∀ i < h, i+d < h → slot w p a i = 0) ∧
    ∀ t < p, F.Evaluates w K (h+1) a t (f t)

variable {F : WordField p} {f g : V → V}

namespace PolyRep

lemma congr (r : PolyRep F w K h d f) (eq : ∀ t < p, f t = g t) :
    PolyRep F w K h d g := by
  obtain ⟨a,la,deg,val⟩ := r
  exact ⟨a,la,deg,fun t ht => by rw [← eq t ht]; exact val t ht⟩

lemma weaken (r : PolyRep F w K h d f) (le : d ≤ n) : PolyRep F w K h n f := by
  obtain ⟨a,la,deg,val⟩ := r
  exact ⟨a,la,fun i hi l => deg i hi (lt_of_le_of_lt (add_le_add_right le _) l),val⟩

lemma constant (R : PolySpace p w K h) (F : WordField p) (d : V) (hc : c < p) :
    PolyRep F w K h d (fun _ => c) := by
  obtain ⟨a, la, last, keep⟩ := slot_replace R.hp R.hk (lt_add_one h) hc 0
  have init (i : V) (hi : i < h) : slot w p a i = 0 :=
    (keep i hi).trans (le_antisymm (slot_le _ _ _ _) (Arithmetic.zero_le _))
  exact ⟨a,la,fun i hi _ => init i hi,fun _ ht => R.eval_constant F ht init last⟩

theorem add (r : PolyRep F w K h d f) (s : PolyRep F w K h d g)
    (R : PolySpace p w K h) : PolyRep F w K h d (fun t => fieldAdd p (f t) (g t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨a,_,da,va⟩ := r
  obtain ⟨b,_,db,vb⟩ := s
  let G := fun i z => z = fieldAdd p (slot w p a i) (slot w p b i)
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  obtain ⟨z,lz,e⟩ := slot_pack (F := G) R.hp R.hk (fun i _ =>
    ⟨_,F.closed.add_lt _ (slot_lt R.hp a i) _ (slot_lt R.hp b i),rfl⟩)
  refine ⟨z,lz,?_,fun t ht => R.eval_add F ht (va t ht) (vb t ht) e⟩
  intro i hi l
  exact (e i (lt_succ_iff_le.mpr hi.le)).trans
    (by rw [da i hi l, db i hi l, F.add_zero F.pow.pos])

theorem scale (r : PolyRep F w K h d f) (R : PolySpace p w K h) (hc : c < p) :
    PolyRep F w K h d (fun t => F.mul c (f t)) := by
  obtain ⟨a,_,da,va⟩ := r
  obtain ⟨z,⟨lz,e⟩,_⟩ := F.scale_forward R.hp R.hk hc a
  refine ⟨z,lz,?_,fun t ht => R.eval_scale F ht hc (va t ht) (fun i hi => (e i hi).symm)⟩
  intro i hi l
  rw [← e i (lt_succ_iff_le.mpr hi.le), da i hi l, F.mul_zero hc]

theorem shift (r : PolyRep F w K h d f) (R : PolySpace p w K h) (lt : d < h) :
    PolyRep F w K h (d+1) (fun t => F.mul t (f t)) := by
  obtain ⟨a,_,da,va⟩ := r
  obtain ⟨u,_,eq⟩ := quotient_pack R.hp R.hk (show h ≤ h+1 from le_self_add) a
  obtain ⟨z,lz,last,keep⟩ := slot_replace R.hp R.hk (lt_add_one h) F.pow.pos u
  have top := da 0 (lt_of_le_of_lt (Arithmetic.zero_le _) lt) (by rwa [zero_add])
  have step (i : V) (hi : i < h) := (keep i hi).trans (eq i hi)
  refine ⟨z,lz,?_,fun t ht => R.eval_shift F ht (va t ht) top step last⟩
  intro i hi l
  have b : i+1+d < h := by rwa [add_assoc, add_comm (1 : V) d]
  exact (step i hi).trans (da _ (lt_of_le_of_lt le_self_add b) b)

end PolyRep

end FFL.FirstOrder.Arithmetic.BoundedPrimes
