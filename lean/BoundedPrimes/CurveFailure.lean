import BoundedPrimes.Candidate

/-! The exact union of two failure events on an anchored curve. The encoder
f occurs in the analysis of failure and is absent from the candidate test. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def Restriction (f : V → V) (w m P K n y q a : V) : Prop :=
  ∀ t < p, ∃ x < P, F.OnCurve w m y t (q%P) (q/P) x ∧ F.Evaluates w K n a t (f x)

instance restriction_defined (f : V → V) [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    (w m P K n : V) : 𝚺ᴬ₀.DefinableRel₃ (F.Restriction f w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Restriction OnCurve curve
  definability

def Failure (f : V → V) (G H : V → V → Prop) (w m P K n D j y z : V) : Prop :=
  ∃ q < P*P, F.Anchor w m P y 1 q z ∧ ∃ a < K, F.Restriction f w m P K n y q a ∧
    (¬ F.Score (G j) (H j) w m P K n D y q a ∨ F.Competitor (G j) (H j) w m P K n D y q a 1)

def FailedTest (R : V → V → V → Prop) (S : V → V → V → V → Prop)
    (w m P K n j y z : V) : Prop :=
  ∃ q < P*P, F.Anchor w m P y 1 q z ∧ ∃ a < K, R y q a ∧
    (¬ S j y q a ∨ ∃ e < K, e ≠ a ∧ S j y q e ∧ F.Common w K n a e 1)

lemma failed_test_defined (R : V → V → V → Prop) (S : V → V → V → V → Prop)
    [𝚺ᴬ₀.DefinableRel₃ R] [𝚺ᴬ₀.DefinableRel₄ S] (w m P K n : V) :
    𝚺ᴬ₀.DefinableRel₃ (F.FailedTest R S w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FailedTest Anchor OnCurve curve
  definability

theorem failure_formula (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (f : V → V) [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    (G H : V → V → Prop) [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] (w m P K n D : V) :
    𝚺ᴬ₀.DefinableRel₃ (F.Failure f G H w m P K n D) := by
  have s := F.score_formula room short G H w m P K n D
  exact F.failed_test_defined (F.Restriction f w m P K n)
    (fun j y q a => F.Score (G j) (H j) w m P K n D y q a) w m P K n

lemma curve_zero (hp : Exponential w p) (m y a b : V) : F.OnCurve w m y 0 a b y := by
  intro i _
  have z (x : V) (hx : x < p) : F.mul 0 x = 0 :=
    congrArg Subtype.val ((F.algebra.mc F.closed.origin ⟨x,hx⟩).trans (F.algebra.mz _))
  have small := F.closed.add_lt _ (slot_lt hp a i) _
    (F.closed.mul_lt _ F.pow.pos _ (slot_lt hp b i))
  rw [curve, z _ small]
  exact congrArg Subtype.val (F.algebra.az ⟨_,slot_lt hp y i⟩)

theorem restriction_at_zero {f : V → V} {y q a : V} (hp : Exponential w p)
    (hP : Exponential (w*m) P) (hK : Exponential (w*n) K)
    (hy : y < P) (hf : f y < p) (e : F.Restriction f w m P K n y q a) :
    F.OutputOne w K n a ↔ f y = 1 := by
  obtain ⟨x, hx, point, value⟩ := e 0 F.pow.pos
  have eq := (F.curve_value hp hP F.pow.pos y (q%P) (q/P)).unique ⟨hx,point⟩
    ⟨hy,F.curve_zero hp m y _ _⟩
  subst x
  exact ⟨fun h => (F.evaluate_unique hp hK le_rfl F.pow.pos a).unique
    ⟨hf,value⟩ ⟨F.closed.size,h⟩, fun h => by rw [h] at value; exact value⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
