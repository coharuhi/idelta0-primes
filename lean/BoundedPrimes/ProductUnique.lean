import BoundedPrimes.ProductFormula

/-! Uniqueness uses induction on the interval size, independently of the
ordering of records and of the length used for certificates. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q x y z u k Q A n : V}

lemma half_below (h : 0 < q) : q/2 < q :=
  div_lt_of_lt_mul (by rw [mul_comm]; exact lt_mul_of_one_lt_left h one_lt_two)

lemma above_two (h : 1 < q) : 2 < q*q :=
  lt_of_le_of_lt (one_lt_iff_two_le.mp h)
    (lt_mul_of_one_lt_left (zero_lt_one.trans h) h)

def Functional (F : V → V → V → Prop) (q : V) : Prop :=
  ∀ x < q, ∀ y < q, ∀ z < q, ∀ u < q, F x y z → F x y u → z = u

lemma subproducts_unique {P : V → Prop}
    (un : Functional (fun x y z => P (claimWord q x y z)) q)
    (hq : 1 < q) (hx : x < q*q) (hy : y < q*q)
    (hz : Subproducts P q x y z) (hu : Subproducts P q x y u) : z = u := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, i, j, l, m, o, rfl⟩ := hz
  obtain ⟨a', ha', b', hb', c', hc', d', hd', e', he', i', j', l', m', o', rfl⟩ := hu
  have pos := zero_lt_one.trans hq
  have xl := mod_lt x pos
  have yl := mod_lt y pos
  have xr : x/q < q := div_lt_of_lt_mul hx
  have yr : y/q < q := div_lt_of_lt_mul hy
  have eq := un _ xr _ yr _ hd _ hd' m m'
  subst d'
  rw [un _ xl _ yl _ ha _ ha' i i', un _ xl _ yr _ hb _ hb' j j',
    un _ xr _ yl _ hc _ hc' l l', un _ (half_below pos) _ hd _ he _ he' o o']

theorem product_unique (k Q A n p : V) : Functional (ProductAt k Q A n p) p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Functional
  induction p using ISigma0.order_induction
  · definability
  case ind p ih =>
    intro x hx y hy z _ u _ hz hu
    have facts {v : V} (h : ProductAt k Q A n p x y v) :
        ProductStep (Certified productRule k Q A n) p x y v :=
      (rule_at _ _ _ _ _).mp (Certified.reason h product_positive)
    rcases facts hz with ⟨a, eq⟩ | ⟨q, _, hq, sq, step⟩ <;>
      rcases facts hu with ⟨b, eq'⟩ | ⟨q', _, hq', sq', step'⟩
    · exact eq.trans eq'.symm
    · exact ((above_two hq').ne (a.symm.trans sq'.symm)).elim
    · exact ((above_two hq).ne (b.symm.trans sq.symm)).elim
    · have eq : q = q' := le_antisymm (Arithmetic.sq_le_sq.mp (by rw [_root_.sq, _root_.sq, sq, sq']))
        (Arithmetic.sq_le_sq.mp (by rw [_root_.sq, _root_.sq, sq, sq']))
      subst q'
      subst p
      exact subproducts_unique (ih q (lt_mul_of_one_lt_left (zero_lt_one.trans hq) hq))
        hq hx hy step step'

end FFL.FirstOrder.Arithmetic.BoundedPrimes
