import BoundedPrimes.IntervalPrices

/-! Package the hypotheses of the interval induction. A leaf interval is empty or has a single target, and injectivity is used only here. -/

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

structure IntervalFrame (F : WordField b) (N l u J h D : V) (T : V → V → V)
    (W : V → V → V → V) (q K M Z B E ω m p : V) (f : V → V)
    (G : V → V → V → V) : Prop where
  data : DensityData F N l u J h D T W q K M Z B E ω
  inject : Compression m p f
  book : IntervalBook F W N l u (256*h) D J m p B ω f G
  last : stageSize N u J = M
  room : M*(2*J+1) ≤ Z
  fee : (1+q)*Z ≤ K

lemma Compression.single (cf : Compression m p f) (hw : w ≤ 1)
    (hx : PreInterval f m a w x) (hy : PreInterval f m a w y) : x = y := by
  have eq (v : V) (hv : PreInterval f m a w v) : f v = a :=
    le_antisymm (lt_succ_iff_le.mp (hv.2.2.trans_le (add_le_add_right hw a))) hv.2.1
  exact cf.inj x hx.1 y hy.1 ((eq x hx).trans (eq y hy).symm)

lemma root_allowance (pos : 0 < K) (pz : Z ≤ K) (eq : B = Z*E)
    (h : K*x ≤ K*y+N*B) : x ≤ y+N*E := by
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add,mul_left_comm K N]
  apply h.trans
  rw [eq]
  exact add_le_add_right (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right pz)) _

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

lemma cheap : Z ≤ K :=
  (le_mul_of_one_le_left (Arithmetic.zero_le _) le_self_add).trans R.fee

lemma unit_allowance : 2*B ≤ K*E := by
  have lo : (2 : V) ≤ 1+q := by
    rw [← one_add_one_eq_two]
    exact add_le_add_right (one_lt_two.le.trans R.data.many) _
  rw [R.data.unit,← mul_assoc]
  exact Arithmetic.mul_le_mul_right ((Arithmetic.mul_le_mul_right lo).trans R.fee)

lemma thin (hw : w ≤ 1) (α : V) :
    ∀ x < stageSize N u J, ∀ y < stageSize N u J,
      Projected F W N u (256*h) D J α (PreInterval f m a w) x →
      Projected F W N u (256*h) D J α (PreInterval f m a w) y → x = y := by
  rintro x _ y _ ⟨i,hi,a,g⟩ ⟨j,hj,c,d⟩
  have eq := R.inject.single hw a c
  subst j
  exact (R.data.proj.total α hi le_rfl).unique g d

theorem base : IntervalStatement G N l u J D p M B E J := by
  intro α hα a _ w _ hp hw
  have st := R.data.proj.stages
  obtain ⟨tree,suf⟩ := R.book.read st le_rfl hα hp
  have hn := st.size (t := J) le_rfl
  have prec := R.data.local_precision J
  have pk := R.data.budget.pk
  rw [intervalError,Arithmetic.sub_self,mul_zero,zero_add,one_mul]
  unfold bookRoot
  rcases eq_or_lt_of_le (Arithmetic.zero_le w) with e|pos
  · have miss : ∀ y < stageSize N u J,
        ¬Projected F W N u (256*h) D J α (PreInterval f m a w) y := by
      rintro _ _ ⟨x,_,f',_⟩
      exact f'.2.1.not_gt (by simpa only [← e,add_zero] using f'.2.2)
    have b := (tree.miss hn R.data.pos prec miss).trans R.unit_allowance
    rw [show B*w = 0 by rw [← e,mul_zero],zero_add]
    exact Arithmetic.mul_le_mul_left ((mul_le_mul_iff_right₀ pk).mp b)
  · have unit : w ≤ 1 := by
      apply (mul_le_mul_iff_right₀ R.data.budget.pm).mp
      rw [mul_one]
      exact hw.trans_eq R.last
    have z := subsingleton_density hn tree suf (R.thin unit α)
    rw [mul_left_comm] at z
    have b := root_allowance pk R.cheap R.data.unit
      (root_precision R.data.pos prec z)
    exact b.trans (add_le_add_left (le_mul_of_one_le_right (Arithmetic.zero_le _)
      (pos_iff_one_le.mp pos)) _)

end IntervalFrame

end FFL.FirstOrder.Arithmetic.BoundedPrimes
