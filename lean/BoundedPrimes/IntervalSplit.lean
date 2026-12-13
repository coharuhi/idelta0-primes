import BoundedPrimes.DensityStep

/-! Split any target interval into a short fixed number of intervals, allowing empty final pieces. The widths sum exactly. -/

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

noncomputable def partStart (w k i : V) := min (k*i) w
noncomputable def partWidth (w k i : V) := partStart w k (i+1) - partStart w k i

theorem part_start_defined (w k : V) : DefinableBoundedFunction₁ (partStart w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun z i => (k*i ≤ w ∧ z=k*i) ∨ (w<k*i ∧ z=w)) := by definability
  refine ⟨⟨&w,fun _ => min_le_right _ _⟩,d.of_iff ?_⟩
  intro v
  rcases le_or_gt (k*v 1) w with l|l
  · simp [partStart,l,l.not_gt]
  · simp [partStart,l,l.not_ge,min_eq_right l.le]

instance part_start_bound (w k : V) : Bounded₁ (partStart w k) := (part_start_defined w k).1
instance part_start_formula (w k : V) : 𝚺ᴬ₀.DefinableFunction₁ (partStart w k) :=
  (part_start_defined w k).2

lemma part_end (w k i : V) :
    partStart w k i + partWidth w k i = partStart w k (i+1) := by
  have e : partStart w k i ≤ partStart w k (i+1) :=
    min_le_min (Arithmetic.mul_le_mul_left le_self_add) le_rfl
  exact (add_comm _ _).trans (sub_add_self_of_le e)

lemma part_fit (hw : a+w ≤ p) (k i : V) :
    a+partStart w k i + partWidth w k i ≤ p := by
  rw [add_assoc,part_end]
  exact (add_le_add_right (min_le_right _ _) a).trans hw

lemma part_small (w k i : V) : partWidth w k i ≤ k := by
  apply le_of_add_le_add_left (a := partStart w k i)
  rw [part_end,partStart,partStart,mul_add,mul_one]
  rcases le_total (k*i) w with e|e
  · rw [min_eq_left e]
    exact min_le_left _ _
  · rw [min_eq_right e]
    exact (min_le_right _ _).trans le_self_add

theorem parts_sum (hw : w ≤ k*q) : Sums q (partWidth w k) w := by
  refine ⟨partStart w k,⟨inferInstance,inferInstance,?_,fun i _ => (part_end w k i).symm⟩,
    min_eq_right hw⟩
  simp [partStart]

theorem parts_cover (pk : 0 < k) (hw : w ≤ k*q) (low : a ≤ y) (high : y < a+w) :
    ∃ i < q, a+partStart w k i ≤ y ∧ y < a+partStart w k i+partWidth w k i := by
  have e : a+(y-a) = y := (add_comm _ _).trans (sub_add_self_of_le low)
  have cut := (add_lt_add_iff_left a).mp (e.trans_lt high)
  have li : (y-a)/k < q := div_lt_of_lt_mul ((cut.trans_le hw).trans_eq (mul_comm _ _))
  refine ⟨_,li,(add_le_add_right ((min_le_left _ _).trans (mul_div_le _ _)) a).trans_eq e,?_⟩
  rw [add_assoc,part_end]
  exact e.symm.trans_lt (add_lt_add_right (lt_min (lt_mul_div _ pk) cut) _)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
