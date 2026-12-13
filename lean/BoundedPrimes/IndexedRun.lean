import BoundedPrimes.MovePlan

/-! One formula for runs indexed by an arbitrary parameter. Pair the parameter with the evaluation point. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {U : V → V → V → V → Prop}

def JoinedImage (F : WordField p) (w K h S : V) (U : V → V → V → V → Prop) (z : V) :=
  PointImage F w K h S (U (z/p)) (z%p)

def JoinedUpdate (F : WordField p) (w K h S : V) (U : V → V → V → V → Prop) (z : V) :=
  PointUpdate F w K h S (U (z/p)) (z%p)

theorem joined_image_defined (F : WordField p) (w K h S : V) (d : 𝚺ᴬ₀.DefinableRel₄ U) :
    𝚺ᴬ₀.DefinableRel₄ (JoinedImage F w K h S U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold JoinedImage PointImage
  definability

theorem joined_update_defined (F : WordField p) (w K h S : V) (d : 𝚺ᴬ₀.DefinableRel₄ U) :
    𝚺ᴬ₀.DefinableRel₄ (JoinedUpdate F w K h S U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := joined_image_defined F w K h S d
  change 𝚺ᴬ₀.DefinableRel₄ (fun z i a b => JoinedImage F w K h S U z i a b ∨
    (b = 0 ∧ ¬ ∃ v < S*S, JoinedImage F w K h S U z i a v))
  definability

def IndexedRun (F : WordField p) (w K h S r m : V) (U : V → V → V → V → Prop) (z : V) :=
  LongRun F w K h S r m (U z)

theorem indexed_run_defined (F : WordField p) (w K h S r m : V) (d : 𝚺ᴬ₀.DefinableRel₄ U) :
    𝚺ᴬ₀.DefinableRel₄ (IndexedRun F w K h S r m U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := small_run_defined (joined_update_defined F w K h S d) w S r m
  have g : 𝚺ᴬ₀.DefinableRel₄ (fun z x i y => ∀ t < p, ∃ a < S*S, ∃ b < S*S,
      ColumnPair F w K h S t x a ∧
      SmallRun (JoinedUpdate F w K h S U) w S r m (t+p*z) i a b ∧
      ColumnPair F w K h S t y b) := by definability
  apply g.of_iff
  intro v
  change IndexedRun F w K h S r m U (v 0) (v 1) (v 2) (v 3) ↔ _
  unfold IndexedRun LongRun ColumnRun
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  unfold SmallRun JoinedUpdate
  rw [low_pack ht,high_pack ht]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
