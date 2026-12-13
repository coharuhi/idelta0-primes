import BoundedPrimes.AppendSegment
import BoundedPrimes.CubeStages

/-! The graph of all shrinking projections, with only the proposed symbol string as the history witness. -/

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

noncomputable def stageVertex (W : V → V → V → V) (N u s t z x : V) :=
  W z (s*t) x % stageSize N u t

noncomputable def stageLabel (s b α t : V) := slot (4*s+4*s) (b*b) α t

noncomputable def stageWord (F : WordField b) (N u s t α y : V) :=
  F.walkWord (y/stageSize N u (t+1)) (stageLabel s b α t)

def Accepted (F : WordField b) (W : V → V → V → V) (N u s t α x z : V) : Prop :=
  ∀ i < t, ReverseSlots s i z (stageWord F N u s i α (stageVertex W N u s i z x))

def Projection (F : WordField b) (W : V → V → V → V) (N u s D t α x y : V) : Prop :=
  ∃ z < D, Accepted F W N u s t α x z ∧ y = stageVertex W N u s t z x

theorem accepted_defined (F : WordField b) (N u s : V) (dw : DefinableBoundedFunction₃ W) :
    𝚺ᴬ₀.DefinableRel₄ (Accepted F W N u s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  have := dw.1
  have := dw.2
  unfold Accepted stageWord stageVertex stageSize stageLabel
  definability

theorem projection_defined (F : WordField b) (N u s D : V) (dw : DefinableBoundedFunction₃ W) :
    𝚺ᴬ₀.DefinableRel₄ (Projection F W N u s D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := accepted_defined F N u s dw
  have := dw.1
  have := dw.2
  unfold Projection stageVertex stageSize
  definability

structure Projector (F : WordField b) (N l u J s D : V)
    (T : V → V → V) (W : V → V → V → V) : Prop where
  stages : CubeStages N l u J
  length : Exponential (4*s) b
  space : Exponential (4*(s*J)) D
  shifts : ShiftFamily l N T
  trace : WordPaths stages.power (s*J) T W

theorem build_projector (F : WordField b) (st : CubeStages N l u J)
    (hb : Exponential (4*s) b) (hD : Exponential (4*(s*J)) D) :
    ∃ T W, Projector F N l u J s D T W := by
  obtain ⟨T,sh⟩ := shift_family st.power
  obtain ⟨W,paths⟩ := prescribed_walks st.power sh hD
  exact ⟨T,W,st,hb,hD,sh,paths⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
