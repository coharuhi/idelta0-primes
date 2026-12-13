import BoundedPrimes.FieldRules

/-! Horner evaluation commutes with coefficientwise addition and scalar multiplication. Both inductions run inside the model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h n a b c x y z u v t i d : V}


structure PolySpace (p w K h : V) : Prop where
  hp : Exponential w p
  hk : Exponential (w*(h+1)) K

namespace PolySpace

variable (R : PolySpace p w K h) (F : WordField p)
include R

lemma eval_add (ht : t < p) (ha : F.Evaluates w K (h+1) a t x)
    (hb : F.Evaluates w K (h+1) b t y)
    (sum : ∀ i < h+1, slot w p c i = fieldAdd p (slot w p a i) (slot w p b i)) :
    F.Evaluates w K (h+1) c t (fieldAdd p x y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, _, hv, rfl⟩ := hb
  obtain ⟨z, lz, hz⟩ := F.horner_exists R.hp R.hk le_rfl ht c
  refine ⟨z, lz, hz, ?_⟩
  suffices ∀ i ≤ h+1, slot w p z i = fieldAdd p (slot w p u i) (slot w p v i) from
    this _ le_rfl
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    rw [hu.1, hv.1, hz.1, F.add_zero F.pow.pos]
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [hu.2 i lt, hv.2 i lt, hz.2 i lt, sum i lt, ih lt.le,
      F.distribute ht (slot_lt R.hp _ _) (slot_lt R.hp _ _)]
    exact F.add_swap (slot_lt R.hp a i) (slot_lt R.hp b i)
      (F.closed.mul_lt _ ht _ (slot_lt R.hp u i)) (F.closed.mul_lt _ ht _ (slot_lt R.hp v i))

lemma eval_scale (ht : t < p) (hc : c < p) (ha : F.Evaluates w K (h+1) a t x)
    (scale : ∀ i < h+1, slot w p b i = F.mul c (slot w p a i)) :
    F.Evaluates w K (h+1) b t (F.mul c x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, lv, hv⟩ := F.horner_exists R.hp R.hk le_rfl ht b
  refine ⟨v, lv, hv, ?_⟩
  suffices ∀ i ≤ h+1, slot w p v i = F.mul c (slot w p u i) from this _ le_rfl
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    rw [hu.1, hv.1, F.mul_zero hc]
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have l := slot_lt R.hp u i
    rw [hu.2 i lt, hv.2 i lt, scale i lt, ih lt.le,
      F.distribute hc (slot_lt R.hp _ _) (F.closed.mul_lt _ ht _ l),
      ← F.associate ht hc l, ← F.associate hc ht l, F.times_comm ht hc]

end PolySpace

end FFL.FirstOrder.Arithmetic.BoundedPrimes
