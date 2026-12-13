import BoundedPrimes.FieldWeights

/-! Proof that the coefficient permutation evaluates to Q(ct) at every t.
The invariant at time i has remaining weight c^(n−i). -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K n c r a b t u v : V}

namespace WordField

variable (F : WordField p)

lemma weighted_step {d x y : V} (hd : d < p) (hc : c < p) (ht : t < p)
    (hx : x < p) (hy : y < p) :
    fieldAdd p (F.mul d x) (F.mul t (F.mul (F.mul c d) y)) =
      F.mul d (fieldAdd p x (F.mul (F.mul c t) y)) := by
  let D : FieldWord p := ⟨d,hd⟩
  let C : FieldWord p := ⟨c,hc⟩
  let T : FieldWord p := ⟨t,ht⟩
  let X : FieldWord p := ⟨x,hx⟩
  let Y : FieldWord p := ⟨y,hy⟩
  let M := F.closed.times
  let S := F.closed.plus
  have am : Std.Associative M := ⟨F.algebra.assocM⟩
  have cm : Std.Commutative M := ⟨F.algebra.mc⟩
  have e : M T (M (M C D) Y) = M D (M (M C T) Y) := by ac_rfl
  exact congrArg Subtype.val ((congrArg (S (M D X)) e).trans
    (F.algebra.dist D X (M (M C T) Y)).symm)

theorem weighted_trace (hp : Exponential w p) (hc : c < p) (ht : t < p)
    (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (hu : F.Horner w n a (F.mul c t) u) (hv : F.Horner w n b t v) :
    ∀ i ≤ n, slot w p v i = F.mul (slot w p r (n-i)) (slot w p u i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    rw [hu.1, hv.1]
    exact (congrArg Subtype.val (F.algebra.mz ⟨_,slot_lt hp r (n-0)⟩)).symm
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [hu.2 i lt, hv.2 i lt, sub i lt, ih lt.le, F.reverse_step h lt]
    exact F.weighted_step (slot_lt hp r _) hc ht (slot_lt hp a i) (slot_lt hp u i)

theorem substitute_evaluation (hp : Exponential w p) (hK : Exponential (w*n) K)
    (hc : c < p) (ht : t < p) (h : F.Weights w n c r) (sub : F.Substitute w n r a b) (y : V) :
    F.Evaluates w K n b t y ↔ F.Evaluates w K n a (F.mul c t) y := by
  obtain ⟨u, lu, hu⟩ := F.horner_exists hp hK le_rfl (F.closed.mul_lt _ hc _ ht) a
  obtain ⟨v, lv, hv⟩ := F.horner_exists hp hK le_rfl ht b
  have eq := F.weighted_trace hp hc ht h sub hu hv n le_rfl
  rw [sub_self, h.1] at eq
  let X : FieldWord p := ⟨_,slot_lt hp u n⟩
  have e : slot w p v n = slot w p u n := eq.trans (congrArg Subtype.val
    ((F.algebra.mc F.closed.unit X).trans (F.algebra.mi X)))
  constructor
  · rintro ⟨z, _, hz, rfl⟩
    exact ⟨u, lu, hu, e.symm.trans (F.horner_unique hv hz n le_rfl)⟩
  · rintro ⟨z, _, hz, rfl⟩
    exact ⟨v, lv, hv, e.trans (F.horner_unique hu hz n le_rfl)⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
