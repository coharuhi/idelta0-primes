import BoundedPrimes.PolynomialScale

/-! Field identities on model words, with explicit interval hypotheses. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p a b x y c : V}

namespace WordField

variable (F : WordField p)
include F

lemma add_zero (ha : a < p) : fieldAdd p a 0 = a := F.laws.1 _ ha
lemma zero_add (ha : a < p) : fieldAdd p 0 a = a :=
  (F.laws.2.2.1 _ F.pow.pos _ ha).trans (F.add_zero ha)
lemma add_self (ha : a < p) : fieldAdd p a a = 0 := F.laws.2.1 _ ha
lemma mul_zero (ha : a < p) : F.mul a 0 = 0 :=
  congrArg Subtype.val (F.algebra.mz ⟨_,ha⟩)
lemma zero_mul (ha : a < p) : F.mul 0 a = 0 :=
  congrArg Subtype.val ((F.algebra.mc F.closed.origin ⟨_,ha⟩).trans (F.algebra.mz _))
lemma mul_one (ha : a < p) : F.mul a 1 = a :=
  congrArg Subtype.val (F.algebra.mi ⟨_,ha⟩)
lemma one_mul (ha : a < p) : F.mul 1 a = a :=
  congrArg Subtype.val ((F.algebra.mc F.closed.unit ⟨_,ha⟩).trans (F.algebra.mi _))
lemma times_comm (ha : a < p) (hb : b < p) : F.mul a b = F.mul b a :=
  congrArg Subtype.val (F.algebra.mc ⟨_,ha⟩ ⟨_,hb⟩)
lemma distribute (hc : c < p) (ha : a < p) (hb : b < p) :
    F.mul c (fieldAdd p a b) = fieldAdd p (F.mul c a) (F.mul c b) :=
  congrArg Subtype.val (F.algebra.dist ⟨_,hc⟩ ⟨_,ha⟩ ⟨_,hb⟩)
lemma associate (hc : c < p) (ha : a < p) (hb : b < p) :
    F.mul (F.mul c a) b = F.mul c (F.mul a b) :=
  congrArg Subtype.val (F.algebra.assocM ⟨_,hc⟩ ⟨_,ha⟩ ⟨_,hb⟩)
lemma add_swap (ha : a < p) (hb : b < p) (hx : x < p) (hy : y < p) :
    fieldAdd p (fieldAdd p a b) (fieldAdd p x y) =
      fieldAdd p (fieldAdd p a x) (fieldAdd p b y) := by
  let A := F.closed.plus
  have am : Std.Associative A := ⟨F.algebra.assocA⟩
  have cm : Std.Commutative A := ⟨F.algebra.ac⟩
  exact congrArg Subtype.val (show A (A ⟨a,ha⟩ ⟨b,hb⟩) (A ⟨x,hx⟩ ⟨y,hy⟩) =
    A (A ⟨a,ha⟩ ⟨x,hx⟩) (A ⟨b,hb⟩ ⟨y,hy⟩) from by ac_rfl)

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
