import BoundedPrimes.CurvePermutation

/-! The change (A,B) ↦ (cA,c²B) preserves the sample space and sends C(t)
to C(ct). Use products in the field for the parameters. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P y t c q z : V}

namespace WordField

variable (F : WordField p)

def Scale (w m c a b : V) : Prop :=
  ∀ i < m, F.mul c (slot w p a i) = slot w p b i

lemma scale_forward (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hc : c < p) (a : V) : ∃! b, b < P ∧ F.Scale w m c a b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i b => F.mul c (slot w p a i) = b
  have d : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  obtain ⟨b, hb, eq⟩ := slot_pack (F := G) hp hP (fun i _ =>
    ⟨_, F.closed.mul_lt _ hc _ (slot_lt hp a i), rfl⟩)
  exact ⟨b, ⟨hb, eq⟩, fun _ e => slot_ext hp hP e.1 hb
    (fun i hi => (e.2 i hi).symm.trans (eq i hi))⟩

lemma scale_backward (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hc : c < p) (nc : c ≠ 0) (b : V) : ∃! a, a < P ∧ F.Scale w m c a b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i a => F.mul c a = slot w p b i
  have d : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  obtain ⟨a, ha, eq⟩ := slot_pack (F := G) hp hP (fun i _ =>
    (F.solve_mul hc nc (slot_lt hp b i)).exists)
  exact ⟨a, ⟨ha,eq⟩, fun u e => slot_ext hp hP e.1 ha
    (fun i hi => F.cancel hc (slot_lt hp u i) (slot_lt hp a i) nc ((e.2 i hi).trans (eq i hi).symm))⟩

def Rescale (w m P c q z : V) : Prop :=
  F.Scale w m c (q%P) (z%P) ∧ F.Scale w m (F.mul c c) (q/P) (z/P)

lemma mul_ne_zero {a b : V} (ha : a < p) (hb : b < p) (na : a ≠ 0) (nb : b ≠ 0) :
    F.mul a b ≠ 0 := by
  have mz : F.mul a 0 = 0 := congrArg Subtype.val (F.algebra.mz ⟨a,ha⟩)
  exact fun h => nb (F.cancel ha hb F.pow.pos na (h.trans mz.symm))

theorem rescale_permutation (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hc : c < p) (nc : c ≠ 0) : PermutationGraph (P*P) (F.Rescale w m P c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have h := F.closed.mul_lt _ hc _ hc
  have ne := F.mul_ne_zero hc hc nc nc
  refine ⟨?_, fun q _ => pair_outputs (F.scale_forward hp hP hc (q%P))
    (F.scale_forward hp hP h (q/P)), fun z _ => pair_outputs
    (F.scale_backward hp hP hc nc (z%P)) (F.scale_backward hp hP h ne (z/P))⟩
  unfold Rescale Scale
  definability

lemma curve_rescale {a b : V} (hy : y < p) (ht : t < p) (hc : c < p) (ha : a < p)
    (hb : b < p) :
    F.curve y t (F.mul c a) (F.mul (F.mul c c) b) = F.curve y (F.mul c t) a b := by
  let A : FieldWord p := ⟨a, ha⟩
  let B : FieldWord p := ⟨b, hb⟩
  let T : FieldWord p := ⟨t, ht⟩
  let C : FieldWord p := ⟨c, hc⟩
  let M := F.closed.times
  let S := F.closed.plus
  have am : Std.Associative M := ⟨F.algebra.assocM⟩
  have cm : Std.Commutative M := ⟨F.algebra.mc⟩
  have e : M T (S (M C A) (M T (M (M C C) B))) = M (M C T) (S A (M (M C T) B)) := by
    unfold M S
    rw [F.algebra.dist, F.algebra.dist]
    exact congrArg₂ S (show M T (M C A) = M (M C T) A by ac_rfl)
      (show M T (M T (M (M C C) B)) = M (M C T) (M (M C T) B) by ac_rfl)
  exact congrArg Subtype.val (congrArg (S ⟨y,hy⟩) e)

theorem rescale_on_curve (hp : Exponential w p) (ht : t < p) (hc : c < p)
    (e : F.Rescale w m P c q z) (y x : V) :
    F.OnCurve w m y t (z%P) (z/P) x ↔ F.OnCurve w m y (F.mul c t) (q%P) (q/P) x := by
  unfold OnCurve
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [← e.1 i hi, ← e.2 i hi, F.curve_rescale (slot_lt hp y i) ht hc
    (slot_lt hp (q%P) i) (slot_lt hp (q/P) i)]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
