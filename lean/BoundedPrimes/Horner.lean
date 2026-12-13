import BoundedPrimes.WordField

/-! Section 5.1. Coefficients in descending order, with the leading term in slot zero.
A trace includes the initial zero and one field word per coefficient. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n x z a b : V}

namespace WordField

variable (F : WordField p)

def Horner (w n a x z : V) : Prop :=
  slot w p z 0 = 0 ∧ ∀ i < n, slot w p z (i+1) =
    fieldAdd p (slot w p a i) (F.mul x (slot w p z i))

instance horner_defined (w : V) : 𝚺ᴬ₀.DefinableRel₄ (F.Horner w) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Horner
  definability

def Evaluates (w K n a x y : V) : Prop :=
  ∃ z < K*p, F.Horner w n a x z ∧ slot w p z n = y

instance evaluates_defined (w K : V) : 𝚺ᴬ₀.DefinableRel₄ (F.Evaluates w K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Evaluates
  definability

theorem horner_exists (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (hx : x < p) (a : V) : ∃ z < K*p, F.Horner w n a x z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i y u => u = fieldAdd p (slot w p a i) (F.mul x y)
  have dr : 𝚺ᴬ₀.DefinableRel₃ R := by unfold R; definability
  have r : Transition R p := fun i y hy => ⟨_, ⟨F.closed.add_lt _ (slot_lt hp a i)
    _ (F.closed.mul_lt _ hx _ hy), rfl⟩, fun _ e => e.2⟩
  obtain ⟨v, le, hv⟩ := place_exists hK hn
  obtain ⟨z, lz, hz⟩ := block_run_exists r hp hK 0 hp.range_pos hn v le hv
  refine ⟨z, lz.trans_le (Arithmetic.mul_le_mul_right le), ?_, ?_⟩
  · simpa using (slot_eq (k := w) (i := 0) (u := 1) (by simp) p z).trans (by simpa using hz.1)
  · intro i hi
    obtain ⟨u, lu, hu⟩ := place_exists hK (hi.le.trans hn)
    rw [slot_eq hu p z, slot_eq (next_place hu hp)]
    simpa only [R, zero_add] using hz.2 i hi u lu hu

theorem horner_unique {z' : V} (hz : F.Horner w n a x z) (hz' : F.Horner w n a x z') :
    ∀ i ≤ n, slot w p z i = slot w p z' i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => hz.1.trans hz'.1.symm
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [hz.2 i lt, hz'.2 i lt, ih lt.le]

theorem evaluate_unique (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (hx : x < p) (a : V) : ∃! y, y < p ∧ F.Evaluates w K n a x y := by
  obtain ⟨z, lz, hz⟩ := F.horner_exists hp hK hn hx a
  refine ⟨_, ⟨slot_lt hp z n, z, lz, hz, rfl⟩, ?_⟩
  rintro _ ⟨_, z', _, hz', rfl⟩
  exact F.horner_unique hz' hz n le_rfl

def Common (w K n a b x : V) : Prop :=
  ∃ y < p, F.Evaluates w K n a x y ∧ F.Evaluates w K n b x y

instance common_defined (w K : V) : 𝚺ᴬ₀.DefinableRel₄ (F.Common w K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Common
  definability

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
