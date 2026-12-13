import BoundedPrimes.ProjectionTotal

/-! Transfer a one-sided mean estimate between arbitrary integer scales with explicit error in units of 1/K. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

lemma scaled_loss (lo : n*K*E ≤ c*B) (hi : n*K*e ≤ c*D) :
    K*(n*(D*E+B*e)) ≤ 2*c*B*D := by
  apply le_of_balance (add_le_add
    (show D*(n*K*E) ≤ D*(c*B) from Arithmetic.mul_le_mul_left lo)
    (show B*(n*K*e) ≤ B*(c*D) from Arithmetic.mul_le_mul_left hi))
  grind only

theorem MeanTree.transfer (hn : Exponential n N)
    (left : MeanTree n N E f P) (right : MeanTree n N e g Q)
    (lo : n*K*E ≤ c*B) (hi : n*K*e ≤ c*D) (base : ∀ x < N, D*f x ≤ B*g x) :
    K*D*P n 0 ≤ K*B*Q n 0 + 2*c*B*D := by
  have t := (left.scale D).compare (right.scale B) hn
    (a := 0) (fun x hx => (base x hx).trans_eq (add_zero _).symm) le_rfl _ hn.range_pos
  rw [zero_add] at t
  have u : K*(D*P n 0) ≤ K*(B*Q n 0+n*(D*E+B*e)) := Arithmetic.mul_le_mul_left t
  rw [← mul_assoc,mul_add,← mul_assoc] at u
  exact u.trans (add_le_add_right (scaled_loss lo hi) _)

theorem MeanTree.to_estimate (hn : Exponential n N)
    (left : MeanTree n N E (fun x => B*truthBit (A x)) P)
    (right : Estimates C n N D W Q) (lo : n*K*E ≤ B) (hi : n*K ≤ W)
    (pos : 0 < W) (inc : ∀ x < N, A x → C x) :
    K*D*P n 0 ≤ B*(K*Q n 0 + 2*D) := by
  have u := left.transfer hn right.mean_tree (c := 1) (B := B) (D := W*D)
    (by rw [one_mul]; exact lo) (by rw [one_mul]; exact Arithmetic.mul_le_mul_right hi)
  have e := u (by
    intro x hx
    have bit : (truthBit (A x) : V) ≤ truthBit (C x) := by
      by_cases a : A x
      · simp [truthBit,a,inc x hx a]
      · simp [truthBit,a]
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left bit))
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance e (by grind only)

theorem FamilyTree.transfer (hn : Exponential n N) (lc : Brief c)
    (left : FamilyTree X n N c D W G) (right : FamilyTree Y n N c σ ρ G')
    (dx : 𝚺ᴬ₀.DefinableRel X) (dy : 𝚺ᴬ₀.DefinableRel Y)
    (lo : n*K ≤ W) (hi : n*K ≤ ρ) (pw : 0 < W) (pr : 0 < ρ)
    (inc : ∀ i < c, ∀ x < N, X i x → Y i x) :
    K*σ*total c (fun i => G i n 0) ≤
      K*D*total c (fun i => G' i n 0) + 2*c*D*σ := by
  have u : n*K*(c*D) ≤ c*(W*D) := by
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right lo)
  have v : n*K*(c*σ) ≤ c*(ρ*σ) := by
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hi)
  have e := (left.aggregate lc dx).transfer hn (right.aggregate lc dy) u v (by
    intro x hx
    have h : tally c (fun i => X i x) ≤ tally c (fun i => Y i x) := by
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
      have : 𝚺ᴬ₀.DefinablePred (fun i => X i x) := by definability
      have : 𝚺ᴬ₀.DefinablePred (fun i => Y i x) := by definability
      apply (lc.tot (bit_defined (fun i => X i x))).mono (lc.tot (bit_defined (fun i => Y i x)))
      intro i h
      by_cases a : X i x
      · simp [truthBit,a,inc i h x hx a]
      · simp [truthBit,a]
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left h))
  apply (mul_le_mul_iff_right₀ (mul_pos pw pr)).mp
  exact le_of_balance e (by grind only)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
