import BoundedPrimes.ProductUnique

/-! Five products at half the width and one new record fit in the cube
of the current bit width. Each record has the same width at all levels. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q A L m a b c d e v : V} {R : Inference V}

lemma certificate_unit (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : 1 ≤ L) (hv : v < Q) (step : R (fun x => v = x) v) :
    Certified R k Q A 1 v := by
  rw [certified_iff]
  exact ⟨_, Stored.single hq ha le hv, fun _ eq => eq ▸ step, fun _ h => h⟩

lemma certificate_five (mono : PositiveRule R) (hq : Exponential k Q)
    (ha : Exponential (k*L) A) {N : V} (le : N ≤ L)
    (fit : m+m+(m+m)+m+1 ≤ N)
    (ua : Certified R k Q A m a) (ub : Certified R k Q A m b)
    (uc : Certified R k Q A m c) (ud : Certified R k Q A m d)
    (ue : Certified R k Q A m e) (hv : v < Q)
    (step : R (fun x => (((a=x ∨ b=x) ∨ (c=x ∨ d=x)) ∨ e=x)) v) :
    Certified R k Q A N v := by
  have lim := fit.trans le
  have h₅ := le_trans le_self_add lim
  have h₄ := le_trans le_self_add h₅
  have h₂ := le_trans le_self_add h₄
  have f := (certified_iff.mp ua).union (certified_iff.mp ub) mono hq ha h₂
  have g := (certified_iff.mp uc).union (certified_iff.mp ud) mono hq ha h₂
  have s := (f.union g mono hq ha h₄).union (certified_iff.mp ue) mono hq ha h₅
  exact (s.append mono hq ha lim hv step).weaken fit

lemma five_calls_fit (pos : 0 < m) :
    m^3+m^3+(m^3+m^3)+m^3+1 ≤ (m+m)^3 := by
  let z := m^3
  have one : 1 ≤ z := pos_iff_one_le.mp (pow_pos pos _)
  have f : (m+m)^3 = z+z+(z+z)+(z+z+(z+z)) := by
    unfold z
    rw [pow_succ (m+m) 2, sq, pow_succ m 2, sq]
    simp only [add_mul, mul_add]
  rw [f, add_assoc (m^3+m^3+(m^3+m^3))]
  exact add_le_add_right ((add_le_add_right one z).trans le_self_add) _

lemma recombine_small {q : V} (hp : Pow2 q) (ha : a < q) (hb : b < q) :
    recombine q a b c d e < q*q := by
  have ex := exponential_of_pow2 hp
  exact pack_lt (field_add_spec ex ha e).1
    (field_add_spec ex (field_add_spec ex hb c).1 d).1

def HasProducts (k Q A n p : V) : Prop :=
  ∀ x < p, ∀ y < p, ∃ z < p, ProductAt k Q A n p x y z

instance has_products_defined (k Q A : V) :
    𝚺ᴬ₀.DefinableRel (HasProducts k Q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold HasProducts ProductAt
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
