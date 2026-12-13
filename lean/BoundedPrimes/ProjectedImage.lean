import BoundedPrimes.CommonTrees

/-! Project a bounded predicate. Appending a label gives the image comparison needed by the one-block density theorem. -/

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

noncomputable def cubeBits (l u t : V) := 2*(l-u*t)

def Projected (F : WordField b) (W : V → V → V → V) (N u s D t α : V) (A : V → Prop) (y : V) :
    Prop := ∃ x < N, A x ∧ Projection F W N u s D t α x y

def UpperImage (F : WordField b) (W : V → V → V → V) (N l u s D E ω t α : V)
    (A : V → Prop) (a : V) : Prop :=
  ∃ P, Estimates (Projected F W N u s D t α A) (cubeBits l u t) (stageSize N u t) E ω P ∧
    P (cubeBits l u t) 0 ≤ a

theorem CubeStages.bits (st : CubeStages N l u J) (ht : t < J) :
    cubeBits l u t = cubeBits l u (t+1) + 2*u := by
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le (st.cut ht.le),add_assoc,add_comm u]
    simpa only [mul_add,mul_one] using sub_add_self_of_le (st.cut (succ_le_iff_lt.mpr ht))
  rw [cubeBits,cubeBits,← mul_add,e]

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem projected_defined (t α : V) (dA : 𝚺ᴬ₀.DefinablePred A) :
    𝚺ᴬ₀.DefinablePred (Projected F W N u s D t α A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  unfold Projected
  definability

theorem project_bound (ht : t < J) (hq : Exponential (2*u) q)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y)
    (bound : ∀ β < D*D, UpperImage F W N l u s D E ω (t+1) β A a) (α : V) :
    ProjectBound F Y s (l-u*(t+1)) (stageSize N u (t+1)) q E ω a
      (Projected F W N u s D t α A) := by
  intro label hlabel
  obtain ⟨β,hβ,eq⟩ := R.append_label ht α hlabel sh paths
  obtain ⟨P,tree,lt⟩ := bound β hβ
  refine ⟨_,P,tree,lt,?_⟩
  rintro v hv y ⟨x,hx,ax,g⟩ step
  rw [← R.stages.ratio ht hq] at hv
  exact ⟨x,hx,ax,(eq x hx y).mpr ⟨v,hv,g,step⟩⟩

end Projector

end FFL.FirstOrder.Arithmetic.BoundedPrimes
