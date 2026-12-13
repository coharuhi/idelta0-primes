import BoundedPrimes.WordLaws

/-! A word in the next field is a pair of words in the preceding field.
The high bit represents the missing element at every level. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p k Q A L : V} {M M' : V → V → V}

noncomputable def coordinates (hp : 0 < p) (x : FieldWord (p*p)) : FieldWord p × FieldWord p :=
  (⟨x.val%p, mod_lt _ hp⟩, ⟨x.val/p, div_lt_of_lt_mul x.2⟩)

theorem coordinates_injective (hp : 0 < p) : Function.Injective (coordinates hp) := by
  intro x y eq
  have e : x.val%p = y.val%p := congrArg (fun z => z.1.val) eq
  have f : x.val/p = y.val/p := congrArg (fun z => z.2.val) eq
  exact Subtype.ext (by
    calc
      x.val = p*(x.val/p)+x.val%p := (div_add_mod _ _).symm
      _ = y.val := by rw [e, f, div_add_mod])

theorem coordinates_surjective (hp : 0 < p) : Function.Surjective (coordinates hp) := by
  rintro ⟨x,y⟩
  refine ⟨⟨_, pack_lt x.2 y.2⟩, ?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · change (x.val+p*y.val)%p = x.val
    rw [add_comm, mul_comm p, mod_mul_add_of_lt _ _ x.2]
  · change (x.val+p*y.val)/p = y.val
    rw [add_comm, div_mul_add' _ _ x.2]

theorem coordinates_mark (pow : Pow2 p) (gt : 1 < p) :
    (p*p)/2 % p = 0 ∧ (p*p)/2 / p = p/2 := by
  have eq : p*p/2 = p*(p/2) := by
    have e : p*(p/2)*2 = p*p := by rw [mul_assoc, pow.div_two_mul_two gt.ne']
    exact (congrArg (fun z => z/2) e.symm).trans (div_mul_left _ zero_lt_two)
  rw [eq, mod_mul_self_right, div_mul_right _ pow.pos]
  exact ⟨rfl, rfl⟩

theorem WordRange.quadratic (pow : Pow2 p)
    (lo : WordRange p (fieldAdd p) M) (hi : WordRange (p*p) (fieldAdd (p*p)) M')
    (step : ∀ x < p*p, ∀ y < p*p, M' x y = quadProduct M p x y)
    (eq : WordEquations p (fieldAdd p) M) : WordEquations (p*p) (fieldAdd (p*p)) M' := by
  apply hi.equations_iff.mpr
  apply binary_transport (lo.equations_iff.mp eq).quadratic (coordinates pow.pos)
    (coordinates_injective _) (coordinates_surjective _)
  · apply Prod.ext <;> apply Subtype.ext <;> simp [coordinates, origin]
  · apply Prod.ext <;> apply Subtype.ext <;>
      simp [coordinates, unit, origin, mod_eq_self_of_lt lo.size, div_eq_zero_of_lt _ lo.size]
  · have e := coordinates_mark pow lo.size
    exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  · intro x y
    have e := field_add_coords (exponential_of_pow2 pow) x.2 y.val
    exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  · intro x y
    let a := M (x.val%p) (y.val%p)
    let d := M (x.val/p) (y.val/p)
    have ha : a < p := lo.mul_lt _ (mod_lt _ pow.pos) _ (mod_lt _ pow.pos)
    have hd : d < p := lo.mul_lt _ (div_lt_of_lt_mul x.2) _ (div_lt_of_lt_mul y.2)
    have left := lo.add_lt _ ha _ (lo.mul_lt _ (half_below pow.pos) _ hd)
    apply Prod.ext <;> apply Subtype.ext
    · change M' x.val y.val % p = fieldAdd p a (M (p/2) d)
      rw [step _ x.2 _ y.2, quadProduct, recombine, add_comm, mul_comm p, mod_mul_add_of_lt _ _ left]
    · change M' x.val y.val / p = _
      rw [step _ x.2 _ y.2, quadProduct, recombine, add_comm, div_mul_add' _ _ left]
      rfl

theorem HasProducts.range (h : HasProducts k Q A L p) (pow : Pow2 p) (gt : 1 < p) :
    WordRange p (fieldAdd p) (fieldMul k Q A L p) :=
  ⟨gt, fun _ hx y _ => (field_add_spec (exponential_of_pow2 pow) hx y).1,
    fun _ hx _ hy => (h.read hx hy).1⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
