import BoundedPrimes.FieldBase
import BoundedPrimes.FieldPredicate

/-! The entire tower in bounded induction. A single set of certificate
parameters suffices for all levels up to the requested width. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q A L H w p : V}

theorem products_within (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (room : ∀ p ≤ H, ∀ x < p, ∀ y < p, ∀ z < p, claimWord p x y z < Q)
    (pw : Pow2 w) (le : w^3 ≤ L) (lp : p ≤ H) (hp : Exponential w p) :
    HasProducts k Q A L p := by
  intro x hx y hy
  obtain ⟨z, l, hit⟩ := product_total hq ha room w pw le _ lp hp _ hx _ hy
  exact ⟨_, l, Certified.weaken hit le⟩

theorem tower_laws (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (room : ∀ p ≤ H, ∀ x < p, ∀ y < p, ∀ z < p, claimWord p x y z < Q)
    (w : V) (pw : Pow2 w) (le : w^3 ≤ L) :
    ∀ p ≤ H, Exponential w p → FieldInvariant k Q A L p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert pw le
  induction w using ISigma0.order_induction
  · definability
  case ind w ih =>
    intro pw le p lp hp
    have cur := products_within hq ha room pw le lp hp
    rcases Pow2.elim'.mp pw with rfl | ⟨_, u, rfl, pu⟩
    · have eq := hp.uniq Exponential.exponential_one_two
      subst p
      exact base_equations cur
    · have lt := lt_mul_of_one_lt_left pu.pos one_lt_two
      have lim := (pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le 3).trans le
      obtain ⟨q, ⟨l, pe⟩, _⟩ := power_initial_segment hp lt.le
      have prev := ih u lt pu lim q (l.trans lp) pe
      have small := products_within hq ha room pu lim (l.trans lp) pe
      have gt := lt_of_le_of_lt (pos_iff_one_le.mp pu.pos) pe.lt
      rw [two_mul] at hp
      have eq := hp.uniq (pe.add_mul pe)
      subst p
      exact (small.range pe.range_pow2 gt).quadratic pe.range_pow2
        (cur.range hp.range_pow2 (lt_trans one_lt_two (above_two gt)))
        (fun _ hx _ hy => product_step cur gt hx hy) prev

def recordBits (w : V) := (w+1)*(4 : V)
def certBits (w : V) := recordBits w * w^3

lemma records_fit (hp : Exponential w p) :
    Exponential (recordBits w) ((2*p)^4) ∧
    ∀ q ≤ p, ∀ x < q, ∀ y < q, ∀ z < q, claimWord q x y z < (2*p)^4 := by
  refine ⟨by simpa only [recordBits, Nat.cast_ofNat] using power_scale hp.succ 4, ?_⟩
  intro q hq x hx y hy z hz
  have l := lt_of_le_of_lt hq (lt_mul_of_one_lt_left hp.range_pos one_lt_two)
  exact claim_fits l (hx.trans l) (hy.trans l) (hz.trans l)

theorem tower_at (pw : Pow2 w) (hp : Exponential w p) (ha : Exponential (certBits w) A) :
    let M := fieldMul (recordBits w) ((2*p)^4) A (w^3) p
    WordRange p (fieldAdd p) M ∧ WordEquations p (fieldAdd p) M := by
  obtain ⟨hq, room⟩ := records_fit hp
  have ha' : Exponential (recordBits w * w^3) A := ha
  have top := products_within hq ha' room pw le_rfl le_rfl hp
  exact ⟨top.range hp.range_pow2 (lt_of_le_of_lt (pos_iff_one_le.mp pw.pos) hp.lt),
    tower_laws hq ha' room w pw le_rfl _ le_rfl hp⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
