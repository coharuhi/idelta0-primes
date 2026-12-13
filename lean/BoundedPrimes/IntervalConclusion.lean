import BoundedPrimes.IntervalInduction

/-! Compare the identity projection with the initial segment and cancel the common positive error unit. -/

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

lemma start_image (α y : V) :
    Projected F W N u (256*h) D 0 α (PreInterval f m 0 p) y ↔ y < m ∧ y < N := by
  constructor
  · rintro ⟨x,hx,⟨xm,_,_⟩,g⟩
    rw [(R.data.proj.identity hx _ _).mp g]
    exact ⟨xm,hx⟩
  · rintro ⟨ym,hy⟩
    exact ⟨y,hy,⟨ym,Arithmetic.zero_le _,by rw [zero_add]; exact R.inject.range _ ym⟩,
      (R.data.proj.identity hy _ _).mpr rfl⟩

theorem conclusion (hm : m ≤ N) (hp : M*p ≤ N) :
    Z*m ≤ Z*p+N*(2*J+2) := by
  have st := R.data.proj.stages
  have zero : (0 : V) ≤ J := Arithmetic.zero_le J
  have α : (0 : V) < D*D := mul_pos R.data.proj.space.range_pos R.data.proj.space.range_pos
  have fit : 0+p ≤ p := (zero_add p).le
  obtain ⟨tree,suf⟩ := R.book.read st zero α fit
  have top := R.interval_induction zero 0 α 0 (Arithmetic.zero_le p) p le_rfl fit
    (by rwa [initial_size])
  have bits : cubeBits l u 0 = 2*l := by rw [cubeBits,mul_zero,sub_zero]
  unfold bookRoot intervalError at top
  rw [initial_size,bits,sub_zero] at top
  rw [initial_size,bits] at tree suf
  have g := tree.relabel (C := fun y => y < m)
    (fun y hy => (R.start_image _ y).trans ⟨And.left,fun e => ⟨e,hy⟩⟩)
  have low := initial_density st.power hm g suf
  have price : ω*(B*m) ≤ ω*(N*G (claimWord 0 0 0 p) (2*l) 0)+(2*l)*(N*B) := by
    rw [← mul_assoc ω B,mul_left_comm ω N]
    exact le_of_not_gt fun bad => low (.inr bad)
  have bound := root_allowance R.data.budget.pk R.cheap R.data.unit
    (root_precision R.data.pos R.data.prec price)
  have pos : 0 < E := by
    rcases eq_or_lt_of_le (Arithmetic.zero_le E) with e|e
    · have b := R.data.unit
      rw [← e,mul_zero] at b
      exact (R.data.denom.ne' b).elim
    · exact e
  have step := bound.trans (add_le_add_left top _)
  rw [R.data.unit] at step
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance step (by grind only)

end IntervalFrame

end FFL.FirstOrder.Arithmetic.BoundedPrimes
