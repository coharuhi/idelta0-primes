import BoundedPrimes.Quadratic
import BoundedPrimes.ProductFunction

/-! Bridge from interval formulas to unrestricted algebra on the subtype of words.
The laws on the left of the bridge can be used in bounded induction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def WordEquations (p : V) (A M : V → V → V) : Prop :=
  (∀ a < p, A a 0 = a) ∧
  (∀ a < p, A a a = 0) ∧
  (∀ a < p, ∀ b < p, A a b = A b a) ∧
  (∀ a < p, ∀ b < p, ∀ d < p, A (A a b) d = A a (A b d)) ∧
  (∀ a < p, M a 0 = 0) ∧
  (∀ a < p, M a 1 = a) ∧
  (∀ a < p, ∀ b < p, M a b = M b a) ∧
  (∀ a < p, ∀ b < p, ∀ d < p, M (M a b) d = M a (M b d)) ∧
  (∀ a < p, ∀ b < p, ∀ d < p, M a (A b d) = A (M a b) (M a d)) ∧
  (∀ a < p, a ≠ 0 → ∃ b < p, M a b = 1) ∧
  ∀ a < p, A (M a a) a ≠ p/2

structure WordRange (p : V) (A M : V → V → V) : Prop where
  size : 1 < p
  add_lt : ∀ a < p, ∀ b < p, A a b < p
  mul_lt : ∀ a < p, ∀ b < p, M a b < p

abbrev FieldWord (p : V) := {x : V // x < p}

variable {p : V} {A M : V → V → V}

namespace WordRange

variable (h : WordRange p A M)

def origin : FieldWord p := ⟨0, zero_lt_one.trans h.size⟩
def unit : FieldWord p := ⟨1, h.size⟩
noncomputable def mark : FieldWord p := ⟨p/2, half_below (zero_lt_one.trans h.size)⟩
def plus (x y : FieldWord p) : FieldWord p := ⟨A x y, h.add_lt _ x.2 _ y.2⟩
def times (x y : FieldWord p) : FieldWord p := ⟨M x y, h.mul_lt _ x.2 _ y.2⟩

theorem equations_iff :
    WordEquations p A M ↔ BinaryLaws h.plus h.times h.origin h.unit h.mark := by
  constructor
  · rintro ⟨z, double, ac, ass, mz, mi, mc, mass, dist, inv, missing⟩
    refine ⟨fun eq => one_ne_zero (congrArg Subtype.val eq),
      fun x => Subtype.ext (z _ x.2), fun x => Subtype.ext (double _ x.2),
      fun x y => Subtype.ext (ac _ x.2 _ y.2),
      fun x y d => Subtype.ext (ass _ x.2 _ y.2 _ d.2),
      fun x => Subtype.ext (mz _ x.2), fun x => Subtype.ext (mi _ x.2),
      fun x y => Subtype.ext (mc _ x.2 _ y.2),
      fun x y d => Subtype.ext (mass _ x.2 _ y.2 _ d.2),
      fun x y d => Subtype.ext (dist _ x.2 _ y.2 _ d.2), ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, e⟩ := inv _ a.2 (fun eq => ha (Subtype.ext eq))
      exact ⟨⟨b, hb⟩, Subtype.ext e⟩
    · exact fun a e => missing _ a.2 (congrArg Subtype.val e)
  intro f
  refine ⟨fun x hx => congrArg Subtype.val (f.az ⟨x,hx⟩),
    fun x hx => congrArg Subtype.val (f.aa ⟨x,hx⟩),
    fun x hx y hy => congrArg Subtype.val (f.ac ⟨x,hx⟩ ⟨y,hy⟩),
    fun x hx y hy d hd => congrArg Subtype.val (f.assocA ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩),
    fun x hx => congrArg Subtype.val (f.mz ⟨x,hx⟩),
    fun x hx => congrArg Subtype.val (f.mi ⟨x,hx⟩),
    fun x hx y hy => congrArg Subtype.val (f.mc ⟨x,hx⟩ ⟨y,hy⟩),
    fun x hx y hy d hd => congrArg Subtype.val (f.assocM ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩),
    fun x hx y hy d hd => congrArg Subtype.val (f.dist ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩), ?_, ?_⟩
  · intro a ha ne
    obtain ⟨b, hb⟩ := f.inverse ⟨a,ha⟩ (fun e => ne (congrArg Subtype.val e))
    exact ⟨_, b.2, congrArg Subtype.val hb⟩
  · exact fun a ha eq => f.missing ⟨a,ha⟩ (Subtype.ext eq)

end WordRange

end FFL.FirstOrder.Arithmetic.BoundedPrimes
