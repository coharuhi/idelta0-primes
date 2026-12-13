import BoundedPrimes.ProjectedImage

/-! The concrete family of projections satisfies the density implication at every level, with one fixed choice of denominator. -/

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

structure DensityData (F : WordField b) (N l u J h D : V) (T : V → V → V)
    (W : V → V → V → V) (q K M Z B E ω : V) : Prop where
  proj : Projector F N l u J (256*h) D T W
  rate : Exponential h K
  short : Brief K
  labels : Brief b
  blocks : Exponential (2*u) q
  many : 2 ≤ q
  small : q < b
  budget : DensityBudget K (12+2*(256*h)+10) q M Z
  denom : 0 < B
  unit : B = Z*E
  pos : 0 < ω
  prec : 2*l*K ≤ ω
  supply : TestSupply (2*l) N (b*b*(q*q)) B ω

namespace DensityData

variable (R : DensityData F N l u J h D T W q K M Z B E ω)
include R

lemma local_supply (ht : t ≤ J) :
    TestSupply (cubeBits l u t) (stageSize N u t) (b*b*(q*q)) B ω :=
  R.supply.low_cube R.proj.stages.power (R.proj.stages.size ht)
    (Arithmetic.mul_le_mul_left (sub_le_self _ _))

lemma local_precision (t : V) : cubeBits l u t*K ≤ ω :=
  (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left (sub_le_self _ _))).trans R.prec

theorem density_step (ht : t < J) (dA : 𝚺ᴬ₀.DefinablePred A)
    (tree : Estimates (Projected F W N u (256*h) D t α A)
      (cubeBits l u t) (stageSize N u t) B ω P)
    (suf : SuffixOnly (cubeBits l u t) (stageSize N u t) P)
    (bound : ∀ β < D*D, UpperImage F W N l u (256*h) D B ω (t+1) β A a)
    (low : M*a ≤ 2*B) :
    q*P (cubeBits l u t) 0 ≤ a+E := by
  have st := R.proj.stages
  have next := succ_le_iff_lt.mpr ht
  obtain ⟨U,Y,sh,paths,mix⟩ := shared_mixing (st.size next) (st.length next)
    R.rate R.short F R.labels R.proj.length R.small
  have images := (R.proj.project_bound ht R.blocks sh paths bound α).sections paths
  have hp := R.local_precision t
  rw [st.bits ht] at hp
  rw [st.bits ht,st.ratio ht R.blocks] at tree suf
  rw [st.bits ht]
  have lq := R.labels.mono R.small.le
  have pc := mul_pos R.proj.length.range_pos R.proj.length.range_pos
  exact density_inequality (st.size next) R.blocks lq (R.labels.mul R.labels) pc R.many
    mix (section_walk_defined F paths.graph _) R.denom R.pos hp (R.local_supply next)
    (R.proj.projected_defined t α dA) tree suf images R.budget R.unit low

end DensityData

end FFL.FirstOrder.Arithmetic.BoundedPrimes
