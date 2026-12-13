import BoundedPrimes.IntervalConclusion

/-! Discharge all combinatorial and definability inputs to the pigeonhole bound, leaving only numerical size conditions. -/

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

structure PigeonScale (N l u J h D q K M Z : V) : Prop where
  stages : CubeStages N l u J
  binary : Pow2 h
  rate : Exponential h K
  short : Brief K
  words : Exponential (4*(256*h*J)) D
  blocks : Exponential (2*u) q
  many : 2 ≤ q
  index : 2*u < 4*(256*h)
  budget : DensityBudget K (12+2*(256*h)+10) q M Z
  last : stageSize N u J = M
  room : M*(2*J+1) ≤ Z
  fee : (1+q)*Z ≤ K

theorem PigeonScale.bound (R : PigeonScale N l u J h D q K M Z)
    (cf : Compression m p f) (hm : m ≤ N) (hp : M*p ≤ N) :
    Z*m ≤ Z*p + N*(2*J+2) := by
  obtain ⟨b,hb,lb,⟨F⟩⟩ := walk_word_space R.binary R.rate R.short
  have small := (R.blocks.monotone_iff hb).mp R.index
  obtain ⟨T,W,proj⟩ := build_projector F R.stages hb R.words
  have hn := R.stages.power
  have height := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  obtain ⟨E,ω,pe,pw,_,_,prec,supply⟩ := arbitrary_supply hn (height.mul R.short)
    (b*b*(q*q) + bookSize J D p)
  have fam := supply.enlarge Z
  have data : DensityData F N l u J h D T W q K M Z (Z*E) E ω :=
    ⟨proj,R.rate,R.short,lb,R.blocks,R.many,small,R.budget,mul_pos R.budget.pz pe,rfl,pw,
      prec,fam.restrict le_self_add⟩
  obtain ⟨G,book⟩ := proj.book cf (fam.restrict le_add_self)
  have frame : IntervalFrame F N l u J h D T W q K M Z (Z*E) E ω m p f G :=
    ⟨data,cf,book,R.last,R.room,R.fee⟩
  exact frame.conclusion hm hp

end FFL.FirstOrder.Arithmetic.BoundedPrimes
