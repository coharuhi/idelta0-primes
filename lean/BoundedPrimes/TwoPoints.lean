import BoundedPrimes.CurveEquations

/-! Eliminate A from two prescribed curve values. The difference of the
nonzero parameters is invertible, so there is exactly one pair (A,B). -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p t t' a b y x x' z z' : V}

namespace WordField

variable (F : WordField p)

lemma eliminate_first (ht : t < p) (ht' : t' < p) (ha : a < p) (hb : b < p)
    (hz : z < p) (hz' : z' < p) (first : fieldAdd p a (F.mul t b) = z) :
    fieldAdd p a (F.mul t' b) = z' ↔ F.mul (fieldAdd p t t') b = fieldAdd p z' z := by
  let T : FieldWord p := ⟨t,ht⟩
  let U : FieldWord p := ⟨t',ht'⟩
  let B : FieldWord p := ⟨b,hb⟩
  let Z : FieldWord p := ⟨z,hz⟩
  have eq : F.closed.plus (F.closed.plus Z (F.closed.times T B)) (F.closed.times U B) =
      F.closed.plus (F.closed.times (F.closed.plus T U) B) Z := by
    rw [F.algebra.assocA, F.algebra.dist', F.algebra.ac Z]
  have e : fieldAdd p (fieldAdd p z (F.mul t b)) (F.mul t' b) =
      fieldAdd p (F.mul (fieldAdd p t t') b) z := congrArg Subtype.val eq
  rw [(F.add_right_iff ha (F.closed.mul_lt _ ht _ hb) hz).mp first, e]
  exact F.add_right_iff (F.closed.mul_lt _ (F.closed.add_lt _ ht _ ht') _ hb) hz hz'

theorem curve_two_points (hy : y < p) (ht : t < p) (ht' : t' < p) (nt : t ≠ 0)
    (nt' : t' ≠ 0) (ne : t ≠ t') (hx : x < p) (hx' : x' < p) :
    ∃ a < p, ∃ b < p, F.curve y t a b = x ∧ F.curve y t' a b = x' ∧
      ∀ u < p, ∀ v < p, F.curve y t u v = x → F.curve y t' u v = x' → u = a ∧ v = b := by
  obtain ⟨z, hz, eq⟩ := F.curve_line hy ht nt hx
  obtain ⟨z', hz', eq'⟩ := F.curve_line hy ht' nt' hx'
  have nz : fieldAdd p t t' ≠ 0 := fun h =>
    F.algebra.sum_ne (a := ⟨t,ht⟩) (b := ⟨t',ht'⟩)
      (fun e => ne (congrArg Subtype.val e)) (Subtype.ext h)
  obtain ⟨b, ⟨hb, eb⟩, ub⟩ := F.solve_mul (F.closed.add_lt _ ht _ ht') nz
    (F.closed.add_lt _ hz' _ hz)
  obtain ⟨a, ⟨ha, ea⟩, ua⟩ := F.curve_one_point hy ht nt hb hx
  have second (u v : V) (hu : u < p) (hv : v < p) (e : F.curve y t u v = x) :
      F.curve y t' u v = x' ↔ F.mul (fieldAdd p t t') v = fieldAdd p z' z :=
    (eq' u hu v hv).trans (F.eliminate_first ht ht' hu hv hz hz' ((eq u hu v hv).mp e))
  refine ⟨a, ha, b, hb, ea, (second _ _ ha hb ea).mpr eb, ?_⟩
  intro u hu v hv e e'
  have same := ub v ⟨hv, (second u v hu hv e).mp e'⟩
  subst v
  exact ⟨ua u ⟨hu,e⟩, rfl⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
