import BoundedPrimes.CharacterBalance

/-! The quadratic curve is evaluated in Horner form. Fixing B and one
nonzero parameter, a desired point determines A uniquely. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p t a b y x z : V}

namespace WordField

variable (F : WordField p)

noncomputable def curve (y t a b : V) :=
  fieldAdd p y (F.mul t (fieldAdd p a (F.mul t b)))

instance curve_defined (y t : V) :
    𝚺ᴬ₀.DefinableFunction₂ (fun a b => F.curve y t a b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold curve
  definability

lemma curve_lt (hy : y < p) (ht : t < p) (ha : a < p) (hb : b < p) :
    F.curve y t a b < p :=
  F.closed.add_lt _ hy _ (F.closed.mul_lt _ ht _
    (F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)))

include F in
lemma add_right_iff (hx : x < p) (hy : y < p) (hz : z < p) :
    fieldAdd p x y = z ↔ x = fieldAdd p z y := by
  let X : FieldWord p := ⟨x,hx⟩
  let Y : FieldWord p := ⟨y,hy⟩
  let Z : FieldWord p := ⟨z,hz⟩
  have e : F.closed.plus X Y = Z ↔ X = F.closed.plus Z Y := by
    constructor
    · intro h
      rw [← h, F.algebra.ac X Y, F.algebra.ac, F.algebra.remove_add]
    · intro h
      rw [h, F.algebra.ac Z Y, F.algebra.ac, F.algebra.remove_add]
  exact ⟨fun h => congrArg Subtype.val (e.mp (Subtype.ext h)),
    fun h => congrArg Subtype.val (e.mpr (Subtype.ext h))⟩

theorem curve_line (hy : y < p) (ht : t < p) (nt : t ≠ 0) (hx : x < p) :
    ∃ z < p, ∀ a < p, ∀ b < p, F.curve y t a b = x ↔ fieldAdd p a (F.mul t b) = z := by
  obtain ⟨z, ⟨hz, eq⟩, un⟩ := F.solve_mul ht nt (F.closed.add_lt _ hx _ hy)
  refine ⟨z, hz, ?_⟩
  intro a ha b hb
  have l := F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)
  have r := F.closed.mul_lt _ ht _ l
  have e : fieldAdd p y (F.mul t (fieldAdd p a (F.mul t b))) =
      fieldAdd p (F.mul t (fieldAdd p a (F.mul t b))) y :=
    congrArg Subtype.val (F.algebra.ac ⟨y,hy⟩ ⟨_,r⟩)
  rw [curve, e, F.add_right_iff r hy hx]
  exact ⟨fun h => un _ ⟨l,h⟩, fun h => by rw [h,eq]⟩

theorem curve_one_point (hy : y < p) (ht : t < p) (nt : t ≠ 0) (hb : b < p) (hx : x < p) :
    ∃! a, a < p ∧ F.curve y t a b = x := by
  obtain ⟨z, hz, hit⟩ := F.curve_line hy ht nt hx
  have l := F.closed.mul_lt _ ht _ hb
  have r := F.closed.add_lt _ hz _ l
  exact ⟨_, ⟨r, (hit _ r _ hb).mpr ((F.add_right_iff r l hz).mpr rfl)⟩,
    fun _ e => (F.add_right_iff e.1 l hz).mp ((hit _ e.1 _ hb).mp e.2)⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
