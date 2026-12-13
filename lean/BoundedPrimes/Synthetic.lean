import BoundedPrimes.DivisionIdentity
import BoundedPrimes.Horner

/-! Synthetic division of a model-length coefficient vector. At each step the
quotient uses the previous Horner values at the chosen point. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n x t u v r a q : V}

def QuotientSlots (w p n v q : V) : Prop :=
  ∀ i < n, slot w p q i = slot w p v (i+1)

theorem quotient_pack (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (v : V) : ∃ q < K, QuotientSlots w p n v q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i y => y = slot w p v (i+1)
  have d : 𝚺ᴬ₀.DefinableRel R := by unfold R; definability
  obtain ⟨q, hq, eq⟩ := slot_pack (F := R) hp hK (fun i _ => ⟨_, slot_lt hp _ _, rfl⟩)
  exact ⟨q, hq, fun i h => eq i (h.trans_le hn)⟩

namespace WordField

variable (F : WordField p)

theorem synthetic (hp : Exponential w p) (hx : x < p) (ht : t < p)
    (hu : F.Horner w (n+1) a x u) (hv : F.Horner w (n+1) a t v)
    (hq : QuotientSlots w p n v q) (hr : F.Horner w n q x r) :
    ∀ i ≤ n, slot w p u (i+1) =
      fieldAdd p (slot w p v (i+1)) (F.mul (fieldAdd p x t) (slot w p r i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let W := fun z i => (⟨slot w p z i, slot_lt hp z i⟩ : FieldWord p)
  let X : FieldWord p := ⟨x, hx⟩
  let T : FieldWord p := ⟨t, ht⟩
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    have lt := lt_succ_iff_le.mpr (Arithmetic.zero_le n)
    rw [hu.2 _ lt, hv.2 _ lt, hu.1, hv.1, hr.1]
    have mz (y : FieldWord p) : F.mul y 0 = 0 := congrArg Subtype.val (F.algebra.mz y)
    rw [mz X, mz T, show F.mul (fieldAdd p x t) 0 = 0 from mz (F.closed.plus X T)]
    exact (congrArg Subtype.val (F.algebra.az (F.closed.plus (W a 0) F.closed.origin))).symm
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have step := lt_succ_iff_le.mpr hi
    rw [hu.2 _ step, hv.2 _ step, hr.2 i lt, hq _ lt, ih lt.le]
    exact congrArg Subtype.val (F.algebra.division_step (W a (i+1)) X T (W v (i+1)) (W r i))

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
