import BoundedPrimes.LeastCompetitor
import BoundedPrimes.ActiveInner

/-! Identify the sign of a polynomial on a packed test and compare two signs by their character values. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


def Minus (w K n a i : V) : Prop :=
  ∃ u < p, F.Evaluates w K n a (testPoint p i) u ∧ F.charBit u (i%p) = 1

instance minus_defined (w K n : V) : 𝚺ᴬ₀.DefinableRel (F.Minus w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Minus testPoint
  definability

lemma minus_iff (hp : Exponential w p) (hK : Exponential (w*n) K)
    {i u : V} (hi : i < testSize p) (hu : u < p) (ev : F.Evaluates w K n a (testPoint p i) u) :
    F.Minus w K n a i ↔ F.charBit u (i%p) = 1 := by
  constructor
  · rintro ⟨v,hv,e,h⟩
    rwa [(F.evaluate_unique hp hK le_rfl (test_point_lt F.closed.size hi) a).unique
      ⟨hv,e⟩ ⟨hu,ev⟩] at h
  · exact fun h => ⟨u,hu,ev,h⟩

lemma char_binary (u v : V) : F.charBit u v = 0 ∨ F.charBit u v = 1 := by
  unfold charBit
  rw [digit_eq (by simp : Exponential (0 : V) 1),div_one]
  apply le_one_iff_eq_zero_or_one.mp
  apply lt_succ_iff_le.mp
  rw [one_add_one_eq_two]
  exact mod_lt _ zero_lt_two

theorem same_sign (hp : Exponential w p) (hK : Exponential (w*n) K)
    {i : V} (hi : i < testSize p) (a b : V) :
    (F.Minus w K n a i ↔ F.Minus w K n b i) ↔
      F.SameChar w K n a b (testPoint p i) (i%p) := by
  have lt := test_point_lt F.closed.size hi
  obtain ⟨u,⟨hu,eu⟩,uu⟩ := F.evaluate_unique hp hK le_rfl lt a
  obtain ⟨v,⟨hv,ev⟩,uv⟩ := F.evaluate_unique hp hK le_rfl lt b
  rw [F.minus_iff hp hK hi hu eu,F.minus_iff hp hK hi hv ev]
  constructor
  · intro e
    refine ⟨u,hu,v,hv,eu,ev,?_⟩
    rcases F.char_binary u (i%p) with z | z <;> rcases F.char_binary v (i%p) with t | t <;>
      simp [z,t] at e ⊢
  · rintro ⟨x,hx,y,hy,ex,ey,e⟩
    rw [uu _ ⟨hx,ex⟩,uv _ ⟨hy,ey⟩] at e
    rw [e]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
