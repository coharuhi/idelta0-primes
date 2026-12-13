import BoundedPrimes.GridLocation
import BoundedPrimes.LagrangeSum

/-! Partial grid interpolation indexed by the remaining high digits of a message location. The composition count k is a standard natural number. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}


noncomputable def tensorDegree (s : V) (k : ℕ) := (k : V)*(2*(s-1))

structure Tensor (F : WordField p) (w K h s m : V) (msg : V → V) (k : ℕ)
    (g : V → V → V) : Prop where
  bound : Bounded₂ g
  formula : 𝚺ᴬ₀.DefinableFunction₂ g
  small : ∀ j x, g j x < p
  grid : ∀ j i x, i < s^k → MatchesGrid w p s k i x → g j x = msg (j*s^k+i)
  degree : ∀ (path : V → V), Bounded₁ path → 𝚺ᴬ₀.DefinableFunction₁ path →
    ∀ y a b, (∀ t < p, F.OnCurve w m y t a b (path t)) →
    ∀ j, PolyRep F w K h (tensorDegree s k) (fun t => g j (path t))

lemma tensor_degree_succ (s : V) (k : ℕ) :
    tensorDegree s (k+1) = tensorDegree s k + 2*(s-1) := by
  rw [tensorDegree,tensorDegree,Nat.cast_succ,add_mul,one_mul]

lemma tensor_index (s i j : V) (k : ℕ) :
    (j*s + i/s^k)*s^k + i%s^k = j*s^(k+1)+i := by
  rw [add_mul, mul_assoc, mul_comm (i/s^k), add_assoc, div_add_mod, pow_succ, mul_comm s (s^k)]

theorem tensor_step {msg : V → V} {k : ℕ} (R : GridRoom p w K h s)
    (T : Tensor F w K h s m msg k g) (km : (k : V) < m)
    (cap : tensorDegree s (k+1) ≤ h) :
    ∃ G, Tensor F w K h s m msg (k+1) G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := T.bound
  have := T.formula
  obtain ⟨U,run⟩ := lagrange_run R F (k : V) T.small
  obtain ⟨S,sum⟩ := lagrange_sum R run
  have := sum.bound
  have := sum.formula
  let G := fun j x => S ⟪j,x⟫ s
  have dg : DefinableBoundedFunction₂ G := by unfold G; definability
  refine ⟨G,dg.1,dg.2,fun j x => sum.small _ _,?_,?_⟩
  · intro j i x hi e
    rw [MatchesGrid] at e
    have digit := grid_digit_lt hi
    have small : slot w p x (k : V) < s := e.2.trans_lt digit
    unfold G
    rw [sum.at_grid R run small j,e.2,T.grid _ _ _ (mod_lt _ (pow_pos R.positive k)) e.1,
      tensor_index]
  · intro path bp dp y a b curve j
    rw [tensor_degree_succ] at cap ⊢
    apply sum.degree (j := j) R
    intro i _
    exact run.degree R cap (slot_lt R.hp y _) (slot_lt R.hp a _) (slot_lt R.hp b _)
      (fun t ht => (curve t ht _ km).symm) (T.degree path bp dp y a b curve _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
