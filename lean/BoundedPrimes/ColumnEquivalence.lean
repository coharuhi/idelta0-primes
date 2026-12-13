import BoundedPrimes.ColumnShift

/-! Equality of column evaluations at a single field point is preserved by XOR and shifts with room. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

def SameColumns (F : WordField p) (w K h S t x y : V) : Prop :=
  ∃ a < S, ColumnState F w K h x t a ∧ ColumnState F w K h y t a

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma same_self (F : WordField p) (ht : t < p) (x : V) : SameColumns F w K h S t x x := by
  obtain ⟨a,⟨ha,g⟩,_⟩ := R.pack F x ht
  exact ⟨a,ha,g,g⟩

lemma same_unique (ht : t < p) (e : SameColumns F w K h S t x y)
    (ha : a < S) (hb : b < S)
    (ca : ColumnState F w K h x t a) (cb : ColumnState F w K h y t b) : a = b := by
  obtain ⟨c,hc,u,v⟩ := e
  exact ((R.pack F x ht).unique ⟨ha,ca⟩ ⟨hc,u⟩).trans
    ((R.pack F y ht).unique ⟨hc,v⟩ ⟨hb,cb⟩)

lemma same_pointwise (ht : t < p)
    (matchAt : ∀ i < w, ∃ z < p, AtColumn F w K h x i t z ∧ AtColumn F w K h y i t z) :
    SameColumns F w K h S t x y := by
  obtain ⟨a,⟨ha,g⟩,_⟩ := R.pack F x ht
  refine ⟨a,ha,g,?_⟩
  intro i hi
  obtain ⟨z,hz,u,v⟩ := matchAt i hi
  rw [(R.point F x i ht).unique ⟨slot_lt R.hp _ _,g i hi⟩ ⟨hz,u⟩]
  exact v

theorem same_sum (ht : t < p) (hx : x < K) (hx' : x' < K)
    (e : SameColumns F w K h S t x x') (g : SameColumns F w K h S t y y') :
    SameColumns F w K h S t (fieldAdd K x y) (fieldAdd K x' y') := by
  obtain ⟨a,_,ax,ax'⟩ := e
  obtain ⟨b,_,by',bv⟩ := g
  apply R.same_pointwise ht
  intro i hi
  exact ⟨_,(field_add_spec R.hp (slot_lt R.hp _ _) _).1,
    R.point_sum ht hx hi (ax i hi) (by' i hi), R.point_sum ht hx' hi (ax' i hi) (bv i hi)⟩

theorem same_shift (ht : t < p) (hx : 2*x < K) (hy : 2*y < K)
    (e : SameColumns F w K h S t x y) : SameColumns F w K h S t (2*x) (2*y) := by
  obtain ⟨a,_,ax,ay⟩ := e
  apply R.same_pointwise ht
  intro i hi
  rcases eq_or_lt_of_le (Arithmetic.zero_le i) with eq|pos
  · subst i
    have top : w-1 < w := (lt_add_one _).trans_eq (sub_add_self_of_le (pos_iff_one_le.mp R.width))
    exact ⟨_,F.closed.mul_lt _ ht _ (slot_lt R.hp _ _),
      R.point_wrap ht hx (ax _ top),R.point_wrap ht hy (ay _ top)⟩
  · have eq := sub_add_self_of_le (pos_iff_one_le.mp pos)
    have l := eq.trans_lt hi
    have u := ax (i-1) ((lt_add_one _).trans l)
    have v := ay (i-1) ((lt_add_one _).trans l)
    rw [← eq]
    exact ⟨_,slot_lt R.hp _ _,R.point_shift l u,R.point_shift l v⟩

end ColumnSpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
