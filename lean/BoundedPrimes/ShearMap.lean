import BoundedPrimes.ControlledStep

/-! XOR of a chosen group of target bits with any bounded function of the complementary bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V → V} {M : V → V → Prop}


def BlockControl (n N : V) (B : V → Prop) (M : V → V → Prop) : Prop :=
  (∀ i < n, ∀ y < N, M i y → B i) ∧
  ∀ y < N, ∀ z < N, (∀ i < n, ¬ B i → digit i y = digit i z) →
    ∀ i < n, (M i y ↔ M i z)

variable {B : V → Prop}

theorem BlockControl.stable (h : BlockControl n N B M) : StableControls n N M := by
  intro j hj y hy z hz e
  by_cases b : B j
  · have c := h.2 y hy z hz (fun i hi nb => e i hi (by rintro rfl; exact nb b))
    exact ⟨c j hj,fun _ i hi => c i (hi.trans_lt hj)⟩
  · exact ⟨iff_of_false (mt (h.1 j hj y hy) b) (mt (h.1 j hj z hz) b),
      fun u => (b (h.1 j hj y hy u)).elim⟩

lemma ChangePrefix.unchanged (h : ChangePrefix n N M j y z) (hi : i < n) (e : ¬ M i y) :
    digit i y = digit i z := by
  have b := h.2 i hi
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;> simp [e,f,g] at b ⊢

theorem BlockControl.involution (h : BlockControl n N B M) (hn : Exponential n N)
    (hy : y < N) (e : ChangePrefix n N M j y z) (t : ChangePrefix n N M j z a) : a = y := by
  have same := h.2 y hy z e.1 (fun i hi nb => e.unchanged hi (mt (h.1 i hi y hy) nb))
  apply word_ext hn t.1 hy
  intro i hi
  rw [t.2 i hi,e.2 i hi,← same i hi]
  by_cases on : i < j ∧ M i y <;> simp [on]

def BlockShear (n N : V) (M : V → V → Prop) (U : V → V) : Prop :=
  ∀ y < N, ChangePrefix n N M n y (U y)

theorem block_shear_exists (hn : Exponential n N) (dM : 𝚺ᴬ₀.DefinableRel M)
    (h : BlockControl n N B M) :
    ∃ U, DefinableBoundedFunction₁ U ∧ BlockShear n N M U ∧ ∀ y < N, U (U y) = y := by
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  exact ⟨T n,matrix_row dt n,fun y _ => run n y,
    fun y hy => h.involution hn hy (run n y) (run n _)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
