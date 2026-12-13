import BoundedPrimes.IntervalFrame

/-! The inductive estimate at the next depth bounds every child projection. Floors suffice for the threshold. -/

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

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

lemma cube_multiple (ht : t ≤ J) : M*(stageSize N u t/M) = stageSize N u t := by
  have st := R.data.proj.stages
  have e : l-u*J ≤ l-u*t := by
    apply (add_le_add_iff_right (u*t)).mp
    rw [sub_add_self_of_le (st.cut ht)]
    exact (add_le_add_right (Arithmetic.mul_le_mul_left ht) _).trans_eq
      (sub_add_self_of_le (st.cut le_rfl))
  have h := st.size (t := J) le_rfl
  rw [R.last] at h
  exact mul_div_self_of_dvd.mpr
    (h.range_pow2.dvd_of_le (st.size ht).range_pow2
      (h.monotone_le (st.size ht) (Arithmetic.mul_le_mul_left e)))

lemma partition (ht : t < J) (hw : M*w ≤ stageSize N u t) :
    ∃ k, M*k = stageSize N u (t+1) ∧ 0 < k ∧ w ≤ k*q := by
  have le := succ_le_iff_lt.mpr ht
  have eq := R.cube_multiple le
  refine ⟨_,eq,?_,?_⟩
  · have pos := (R.data.proj.stages.size le).range_pos
    rcases eq_or_lt_of_le (Arithmetic.zero_le (stageSize N u (t+1)/M)) with z|l'
    · rw [← z,mul_zero] at eq
      exact (pos.ne' eq.symm).elim
    · exact l'
  · apply (mul_le_mul_iff_right₀ R.data.budget.pm).mp
    rw [← mul_assoc,eq,← R.data.proj.stages.ratio ht R.data.blocks]
    exact hw

theorem lower_upper (ht : t ≤ J) (ih : IntervalStatement G N l u J D p M B E t)
    (hp : a+w ≤ p) (hw : M*w ≤ stageSize N u t) (hα : α < D*D) :
    UpperImage F W N l u (256*h) D B ω t α (PreInterval f m a w)
      (B*w/stageSize N u t + intervalError J t E) := by
  have st := R.data.proj.stages
  have r := (R.book.read st ht hα hp).1
  have e := ih α hα a (le_self_add.trans hp) w (le_add_self.trans hp) hp hw
  exact ⟨_,r,root_floor (st.size ht).range_pos e⟩

theorem child (ht : t < J) (ih : IntervalStatement G N l u J D p M B E (t+1))
    (hα : α < D*D) (hp : a+w ≤ p) (hw : M*w ≤ stageSize N u (t+1)) :
    q*bookRoot G l u t α a w ≤
      B*w/stageSize N u (t+1) + intervalError J (t+1) E + E := by
  have st := R.data.proj.stages
  have next := succ_le_iff_lt.mpr ht
  obtain ⟨tree,suf⟩ := R.book.read st ht.le hα hp
  have fee := error_fits R.room R.data.unit (t+1)
  exact R.data.density_step ht (R.inject.pre a w) tree suf
    (fun _ hβ => R.lower_upper next ih hp hw hβ)
    (threshold_fits (st.size next).range_pos hw fee)

end IntervalFrame

end FFL.FirstOrder.Arithmetic.BoundedPrimes
