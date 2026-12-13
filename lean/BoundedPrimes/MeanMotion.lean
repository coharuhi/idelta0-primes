import BoundedPrimes.WalkBounds

/-! The expectation of a lazy step agrees with the current expectation, to the explicit cost of the eight changes of variables. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

def BothMeans (n N w E : V) (f g : V → V) : Prop :=
  MeanLE n N w E f g ∧ MeanLE n N w E g f

lemma BothMeans.add (x : BothMeans n N w E f g) (y : BothMeans n N w F p q) :
    BothMeans n N w (E+F) (fun i => f i+p i) (fun i => g i+q i) :=
  ⟨x.1.add y.1,x.2.add y.2⟩

lemma BothMeans.change (x : BothMeans n N w E f g)
    (e : ∀ i < N, p i + g i = q i + f i) :
    BothMeans n N w E p q :=
  ⟨x.1.weaken (fun i hi => (e i hi).le),x.2.weaken (fun i hi => (e i hi).ge)⟩

theorem motion_mean (moves : ∀ i < 4, MoveCost n N w E b (T i))
    (df : DefinableBoundedFunction₁ f) (cap : ∀ y < N, f y ≤ b) :
    BothMeans n N w (4*E) (fun y => 4*f y) (fourMoved T f) := by
  have x := quad_mean (P := fun _ y => f y) (Q := fun i y => f (T i y))
    (fun i hi => (moves i hi f df cap).1)
  have z := quad_mean (Q := fun _ y => f y) (P := fun i y => f (T i y))
    (fun i hi => (moves i hi f df cap).2)
  simp only [four_const] at x z
  exact ⟨x,z⟩

theorem step_mean (moves : ∀ i < 4, MoveCost n N w E b (T i))
    (flips : ∀ i < 4, MoveCost n N w F b (U i))
    (df : DefinableBoundedFunction₁ f) (cap : ∀ y < N, f y ≤ b) (step : LazyStep N T U f g) :
    BothMeans n N w (4*E+4*F) (fun y => 16*f y) (fun y => 16*g y) := by
  apply ((motion_mean moves df cap).add (motion_mean flips df cap)).change
  intro i hi
  rw [step i hi]
  grind only

lemma BothMeans.roots (d : BothMeans n N w a f g) (hn : Exponential n N)
    (u : MeanTree n N E (fun y => w*f y) r) (v : MeanTree n N E (fun y => w*g y) s) :
    ¬ Apart (a+n*(E+E)) (r n 0) (s n 0) :=
  fun bad => bad.elim (d.1.bound hn u v).not_gt (d.2.bound hn v u).not_gt

end FFL.FirstOrder.Arithmetic.BoundedPrimes
