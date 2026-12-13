import BoundedPrimes.ProjectionStep

/-! Bounded induction proves totality and uniqueness of the entire family of shrinking projections. -/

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

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem total (α : V) (hx : x < N) (ht : t ≤ J) :
    ∃! y, Projection F W N u s D t α x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have all : ∀ i ≤ J, ∃ y < stageSize N u i, Projection F W N u s D i α x y ∧
      ∀ v < stageSize N u i, Projection F W N u s D i α x v → v = y := by
    intro i
    induction i using ISigma0.succ_induction
    · unfold stageSize
      definability
    case zero =>
      intro _
      exact ⟨x,by rwa [initial_size],(R.identity hx α x).mpr rfl,
        fun v _ => (R.identity hx α v).mp⟩
    case succ i ih =>
      intro top
      have hi := succ_le_iff_lt.mp top
      obtain ⟨v,hv,gv,uv⟩ := ih hi.le
      obtain ⟨U,sh⟩ := shift_family (R.stages.size top)
      obtain ⟨Y,paths⟩ := prescribed_walks (R.stages.size top) sh R.length
      obtain ⟨y,gy,uy⟩ := paths.one_block sh F (stageLabel s b α i) v
      refine ⟨y,gy.1,(R.step hi hx sh paths α y).mpr ⟨v,hv,gv,gy⟩,?_⟩
      intro a _ ga
      obtain ⟨w,hw,gw,e⟩ := (R.step hi hx sh paths α a).mp ga
      rw [uv w hw gw] at e
      exact uy a e
  obtain ⟨y,_,g,e⟩ := all t ht
  exact ⟨y,g,fun v h => e v (R.visible ht h) h⟩

end Projector

theorem shrinking_projections (F : WordField b) (hn : Exponential (2*l) N)
    (fit : 2+u*J ≤ l) (hb : Exponential (4*s) b) (hD : Exponential (4*(s*J)) D) :
    ∃ T W, Projector F N l u J s D T W ∧
      𝚺ᴬ₀.DefinableRel₄ (Projection F W N u s D) ∧
      (∀ α, ∀ x < N, ∀ t ≤ J, ∃! y, Projection F W N u s D t α x y) ∧
      (∀ α, ∀ x < N, ∀ y, Projection F W N u s D 0 α x y ↔ y = x) ∧
      (∀ t < J, ∀ α, ∀ x < N, ∀ y, Projection F W N u s D (t+1) α x y →
        y < stageSize N u (t+1)) := by
  obtain ⟨T,W,R⟩ := build_projector F (show CubeStages N l u J from ⟨hn,fit⟩) hb hD
  exact ⟨T,W,R,projection_defined F N u s D R.trace.graph,fun α _ hx _ ht => R.total α hx ht,
    fun α _ hx y => R.identity hx α y,fun _ ht _ _ _ _ => R.visible (succ_le_iff_lt.mpr ht)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
