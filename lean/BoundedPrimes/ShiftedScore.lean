import BoundedPrimes.PackProduct
import BoundedPrimes.CountFamily

/-! Represent a signed point score by adding p. The shift keeps all summands in the nonnegative part of the model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p P m a b c : V} {A B : V → Prop} {w : V → V}

noncomputable def votes (p P : V) (A : V → Prop) (x : V) : V :=
  tally p (fun v => A (x+P*v))

lemma votes_defined (l : Brief p) (P : V) (dA : 𝚺ᴬ₀.DefinablePred A) :
    DefinableBoundedFunction₁ (votes p P A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun x v => A (x+P*v)) := by definability
  exact l.family (bit_matrix (fun x v => A (x+P*v)))

lemma votes_bound (l : Brief p) (P : V) (dA : 𝚺ᴬ₀.DefinablePred A) (x : V) :
    votes p P A x ≤ p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun v => A (x+P*v)) := by definability
  exact count_bit_bound (l.choose_count (fun v => A (x+P*v)))

def Shifted (p P : V) (A B : V → Prop) (w : V → V) : Prop :=
  ∀ x, w x + votes p P B x = p + votes p P A x

lemma shift_difference {f g : V → V} (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (p : V) :
    DefinableBoundedFunction₁ (fun x => p + f x - g x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  definability

theorem shifted_exists (l : Brief p) (P : V)
    (dA : 𝚺ᴬ₀.DefinablePred A) (dB : 𝚺ᴬ₀.DefinablePred B) :
    ∃ w, DefinableBoundedFunction₁ w ∧ Shifted p P A B w ∧ ∀ x < P, w x ≤ 2*p := by
  refine ⟨_,shift_difference (votes_defined l P dA) (votes_defined l P dB) p,?_,?_⟩
  · intro x
    exact sub_add_self_of_le ((votes_bound l P dB x).trans le_self_add)
  · intro x _
    rw [two_mul]
    exact (sub_le_self _ _).trans (add_le_add_right (votes_bound l P dA x) _)

lemma flatten_votes (l : Brief p) (r : Brief P)
    (dA : 𝚺ᴬ₀.DefinablePred A) (ha : CountOf (P*p) A a) : total P (votes p P A) = a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun x v => A (x+P*v)) := by definability
  exact (r.swap l (bit_matrix (fun x v => A (x+P*v)))).trans
    ((r.pack l (bit_defined A)).symm.trans (Sums.total_eq ha))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
