import BoundedPrimes.PolySchema

/-!
Extensional rules for short sums. A running sum is a bounded-definable
function on the model. The entries themselves need only be known on the
given interval. All induction predicates below use the running sums.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- A bounded-definable running sum up to the endpoint n. -/
structure Running (n : V) (f u : V → V) : Prop where
  bounded : Bounded₁ u
  formula : 𝚺ᴬ₀.DefinableFunction₁ u
  zero : u 0 = 0
  next : ∀ i < n, u (i + 1) = u i + f i

def Sums (n : V) (f : V → V) (a : V) : Prop := ∃ u, Running n f u ∧ u n = a

variable {n m a b : V} {f g u v : V → V}

lemma Running.restrict (hu : Running n f u) (hm : m ≤ n) : Running m f u :=
  ⟨hu.bounded, hu.formula, hu.zero, fun i h => hu.next i (lt_of_lt_of_le h hm)⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma Running.sums (hu : Running n f u) : Sums n f (u n) := ⟨u, hu, rfl⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma Sums.congr (ha : Sums n f a) (e : ∀ i < n, f i = g i) : Sums n g a := by
  obtain ⟨u, hu, endpt⟩ := ha
  exact ⟨u, ⟨hu.bounded, hu.formula, hu.zero,
    fun i hi => by rw [hu.next i hi, e i hi]⟩, endpt⟩

theorem Sums.mono (ha : Sums n f a) (hb : Sums n g b) (le : ∀ i < n, f i ≤ g i) :
    a ≤ b := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  suffices ∀ i ≤ n, u i ≤ v i from this n le_rfl
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero => simp [hu.zero, hv.zero]
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [hu.next i lt, hv.next i lt]
    exact (add_le_add_left (ih lt.le) (f i)).trans (add_le_add_right (le i lt) _)

theorem Sums.unique (ha : Sums n f a) (hb : Sums n f b) : a = b :=
  le_antisymm (ha.mono hb (fun _ _ => le_rfl)) (hb.mono ha (fun _ _ => le_rfl))

theorem Sums.add (ha : Sums n f a) (hb : Sums n g b) :
    Sums n (fun i => f i + g i) (a + b) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  have hd : DefinableBoundedFunction₁ (fun i => u i + v i) := by definability
  refine ⟨fun i => u i + v i, ⟨hd.1, hd.2, by simp [hu.zero, hv.zero], ?_⟩, rfl⟩
  intro i hi
  rw [hu.next i hi, hv.next i hi]
  ac_rfl

theorem Sums.scale (ha : Sums n f a) (c : V) :
    Sums n (fun i => c * f i) (c * a) := by
  obtain ⟨u, hu, rfl⟩ := ha
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have hd : DefinableBoundedFunction₁ (fun i => c * u i) := by definability
  exact ⟨fun i => c * u i, ⟨hd.1, hd.2, by simp [hu.zero],
    fun i hi => by rw [hu.next i hi, mul_add]⟩, rfl⟩

theorem sum_constant (n c : V) : Sums n (fun _ => c) (n * c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : DefinableBoundedFunction₁ (fun i => i * c) := by definability
  exact ⟨fun i => i * c, ⟨hd.1, hd.2, by simp, fun _ _ => by simp [add_mul]⟩, rfl⟩

theorem sum_zero (n : V) : Sums n (fun _ => (0 : V)) 0 := by
  simpa using sum_constant n 0

theorem Sums.bound (ha : Sums n f a) (h : ∀ i < n, f i ≤ b) : a ≤ n * b :=
  ha.mono (sum_constant n b) h

/-- Split two consecutive intervals by the uniqueness of the shifted run. -/
theorem sum_append (whole : Sums (n + m) f a) (left : Sums n f b)
    {c : V} (right : Sums m (fun i => f (n + i)) c) : a = b + c := by
  obtain ⟨u, hu, rfl⟩ := whole
  obtain ⟨v, hv, rfl⟩ := right
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  suffices ∀ i ≤ m, u (n + i) = b + v i from this m le_rfl
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _
    rw [add_zero, hv.zero, add_zero]
    exact (hu.restrict le_self_add).sums.unique left
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [← add_assoc, hu.next _ (add_lt_add_right lt _), hv.next i lt, ih lt.le, add_assoc]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
