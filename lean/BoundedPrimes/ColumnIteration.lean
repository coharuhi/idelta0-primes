import BoundedPrimes.ColumnTransport

/-! Iterate long pairs under an invariant using only preservation of equal evaluations at each point. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

def LongRun (F : WordField p) (w K h S r m : V) (D : V → V → V → Prop) :=
  ColumnRun F (PointUpdate F w K h S D) w K h S r m

theorem long_run_defined (F : WordField p) (w K h S r m : V) (dD : 𝚺ᴬ₀.DefinableRel₃ D) :
    𝚺ᴬ₀.DefinableRel₃ (LongRun F w K h S r m D) :=
  column_run_defined F (point_update_defined F w K h S dD) w K h S r m

structure LongIteration (K L : V) (I : V → V → Prop) (D G : V → V → V → Prop) : Prop where
  graph : 𝚺ᴬ₀.DefinableRel₃ G
  total : ∀ x < K*K, I 0 x → ∀ i ≤ L, ∃! y, y < K*K ∧ I i y ∧ G x i y
  unique : ∀ x i, i ≤ L → ∀ y < K*K, ∀ z < K*K, G x i y → G x i z → y = z
  zero : ∀ x, G x 0 x
  step : ∀ x i, i < L → ∀ y < K*K, ∀ z < K*K, G x i y → D i y z → G x (i+1) z

theorem ColumnRoom.transfer (R : ColumnRoom n p w K h S r m) (hL : L ≤ n)
    (dI : 𝚺ᴬ₀.DefinableRel I) (dD : 𝚺ᴬ₀.DefinableRel₃ D) (res : Respects F w K h S D)
    (advance : ∀ i < L, ∀ y < K*K, I i y → ∃ z < K*K, I (i+1) z ∧ D i y z) :
    LongIteration K L I D (LongRun F w K h S r m D) := by
  have dt := point_update_defined F w K h S dD
  have tr := R.point_transition res
  refine ⟨long_run_defined F w K h S r m dD,?_,?_,R.run_zero dt tr F,?_⟩
  · intro x hx ix
    apply R.simulate dt tr hL dI hx ix
    intro i hi y hy iy
    obtain ⟨z,hz,iz,d⟩ := advance i hi y hy iy
    exact ⟨z,hz,iz,fun _ _ _ _ _ _ u v => .inl ⟨y,hy,z,hz,d,u,v⟩⟩
  · intro x i hi y hy z hz g f
    exact R.run_unique dt tr (hi.trans hL) hy hz g f
  · intro x i hi y hy z hz g d
    exact R.run_succ dt tr (hi.trans_le hL) g (fun _ _ _ _ _ _ u v => .inl ⟨y,hy,z,hz,d,u,v⟩)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
