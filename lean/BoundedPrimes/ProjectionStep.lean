import BoundedPrimes.ProjectionAppend

/-! The projection at the next depth is exactly the current projection followed by one smaller-cube permutation. -/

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

def OneBlock (F : WordField b) (Y : V → V → V → V) (M s a x y : V) : Prop :=
  y < M ∧ Y (F.walkWord (x/M) a) s y = x%M

lemma one_block_defined (F : WordField b) (d : DefinableBoundedFunction₃ Y) (M s : V) :
    𝚺ᴬ₀.DefinableRel₃ (OneBlock F Y M s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.1
  have := d.2
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  unfold OneBlock
  definability

theorem WordPaths.one_block (paths : WordPaths hm s U Y) (sh : ShiftFamily r M U)
    (F : WordField b) (a x : V) : ∃! y, OneBlock F Y M s a x y :=
  (paths.permutation sh (F.walkWord (x/M) a) le_rfl).forward _ (mod_lt x hm.range_pos)

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

lemma last_block (ht : t < J) (hx : x < N)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y)
    (g : Accepted F W N u s (t+1) α x z) :
    OneBlock F Y (stageSize N u (t+1)) s (stageLabel s b α t)
      (stageVertex W N u s t z x) (stageVertex W N u s (t+1) z x) := by
  have step := R.trace.reverse_segment paths R.shifts sh (sub_le_self _ _) ht hx (g t (lt_add_one t))
  refine ⟨R.stage_range (succ_le_iff_lt.mpr ht) x z,?_⟩
  have eq := reduce_twice (R.stages.size (succ_le_iff_lt.mpr ht)) (R.stages.size ht.le)
    (R.stages.nested ht) (W z (s*t) x)
  exact step.trans eq.symm

theorem step (ht : t < J) (hx : x < N)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y) (α y : V) :
    Projection F W N u s D (t+1) α x y ↔
      ∃ v < stageSize N u t, Projection F W N u s D t α x v ∧
        OneBlock F Y (stageSize N u (t+1)) s (stageLabel s b α t) v y := by
  constructor
  · rintro ⟨z,hz,g,rfl⟩
    refine ⟨_,R.stage_range ht.le x z,⟨z,hz,?_,rfl⟩,R.last_block ht hx sh paths g⟩
    exact fun i hi => g i (hi.trans (lt_add_one _))
  · rintro ⟨v,_,old,last⟩
    obtain ⟨z,hz,g,rfl⟩ := R.extend ht hx old
    exact ⟨z,hz,g,(paths.one_block sh F _ _).unique last (R.last_block ht hx sh paths g)⟩

theorem append_label (ht : t < J) (α : V) (ha : a < b*b)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y) :
    ∃ β < D*D, ∀ x < N, ∀ y,
      Projection F W N u s D (t+1) β x y ↔
        ∃ v < stageSize N u t, Projection F W N u s D t α x v ∧
          OneBlock F Y (stageSize N u (t+1)) s a v y := by
  obtain ⟨β,hβ,last,eq⟩ := R.label_extend ht α ha
  refine ⟨β,hβ,?_⟩
  intro x hx y
  rw [R.step ht hx sh paths,last]
  apply exists_congr
  intro v
  exact and_congr_right (fun _ => and_congr (label_agree F W N u D x v eq) Iff.rfl)

end Projector

end FFL.FirstOrder.Arithmetic.BoundedPrimes
