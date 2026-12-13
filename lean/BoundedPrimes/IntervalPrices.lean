import BoundedPrimes.IntervalUnion

/-! A scaled form of (17). Only the error denominator Z needs to divide the tree scale. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

noncomputable def intervalError (J t E : V) := (2*(J-t)+1)*E

lemma error_next (ht : t < J) (E : V) :
    intervalError J t E = intervalError J (t+1) E + E + E := by
  have eq := (reverse_index ht).2.2
  unfold intervalError
  rw [eq]
  grind only

lemma error_fits (room : M*(2*J+1) ≤ Z) (de : B = Z*E) (t : V) :
    M*intervalError J t E ≤ B := by
  rw [intervalError,← mul_assoc,de]
  have e : 2*(J-t)+1 ≤ 2*J+1 :=
    add_le_add_left (Arithmetic.mul_le_mul_left (sub_le_self J t)) _
  exact Arithmetic.mul_le_mul_right ((Arithmetic.mul_le_mul_left e).trans room)

lemma root_floor (pN : 0 < N) (h : N*x ≤ B*w+N*E) : x ≤ B*w/N+E := by
  have e := div_monotone h N
  rwa [div_mul_right _ pN,div_add_mul_self' _ _ pN] at e

lemma threshold_fits (pN : 0 < N) (low : M*w ≤ N) (fee : M*E ≤ B) :
    M*(B*w/N+E) ≤ 2*B := by
  rw [mul_add,two_mul]
  apply add_le_add _ fee
  apply (mul_le_mul_iff_right₀ pN).mp
  calc
    _ = M*(N*(B*w/N)) := by ac_rfl
    _ ≤ M*(B*w) := Arithmetic.mul_le_mul_left (mul_div_le _ _)
    _ = B*(M*w) := by ac_rfl
    _ ≤ B*N := Arithmetic.mul_le_mul_left low
    _ = _ := mul_comm _ _

theorem add_child_prices (ht : t < J) (hw : w ≤ k*q)
    (run : Sums q g r)
    (root : x ≤ r+E)
    (child : ∀ i < q, q*g i ≤ B*partWidth w k i / N + intervalError J (t+1) E + E) :
    N*q*x ≤ B*w+N*q*intervalError J t E := by
  have h := ((parts_sum hw).scale B).add
    (sum_constant q (N*(intervalError J (t+1) E + E)))
  have bound : N*q*r ≤ B*w+q*(N*(intervalError J (t+1) E + E)) := by
    apply (run.scale (N*q)).mono h
    intro i hi
    rw [mul_assoc N q]
    have le := child i hi
    rw [add_assoc] at le
    exact (Arithmetic.mul_le_mul_left le).trans (by
      rw [mul_add]
      exact add_le_add_left (mul_div_le _ _) _)
  rw [error_next ht]
  have e : N*q*x ≤ N*q*(r+E) := Arithmetic.mul_le_mul_left root
  rw [mul_add] at e
  exact e.trans ((add_le_add_left bound _).trans_eq (by grind only))

def IntervalStatement (G : V → V → V → V) (N l u J D p M B E t : V) : Prop :=
  ∀ α < D*D, ∀ a ≤ p, ∀ w ≤ p, a+w ≤ p → M*w ≤ stageSize N u t →
    stageSize N u t * bookRoot G l u t α a w ≤
      B*w + stageSize N u t * intervalError J t E

theorem interval_statement_defined (dg : DefinableBoundedFunction₃ G) (N l u J D p M B E : V) :
    𝚺ᴬ₀.DefinablePred (IntervalStatement G N l u J D p M B E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  unfold IntervalStatement stageSize bookRoot intervalError cubeBits claimWord
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
