import BoundedPrimes.PackFour

/-! A single lane sum before the shift and its two pullbacks after the shifts. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


noncomputable def laneSum (l : V) (r : V → V → V) (b y : V) :=
  total (l-2) (fun i => r (axis (2*l) b i) y)

noncomputable def interior (l : V) (r : V → V → V) (y : V) :=
  laneSum l r 0 y+laneSum l r 1 y

theorem lane_defined (h : Brief (l-2)) (dr : DefinableBoundedFunction₂ r) (b : V) :
    DefinableBoundedFunction₁ (laneSum l r b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  exact h.family (q := fun y i => r (axis (2*l) b i) y) (by unfold axis; definability)

theorem lane_bound (h : Brief (l-2)) (dr : DefinableBoundedFunction₂ r) (hb : b < 2)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ a) (hy : y < N) : laneSum l r b y ≤ (l-2)*a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  have d : DefinableBoundedFunction₁ (fun i => r (axis (2*l) b i) y) := by unfold axis; definability
  exact (h.tot d).bound (fun i hi => cap _ (axis_lt hb (hi.trans_le (sub_le_self _ _))) y hy)

lemma ShiftFamily.at_code (h : ShiftFamily l N T) (hb : b < 2) (hj : j < 2) (i : V) :
    BlockShear (2*l) N (ShiftControl l b (1-b) (1+j)) (T (shiftCode b j i)) := by
  have e := h.shear (shiftCode b j i)
  rwa [across,low_lane hb,low_distance hb hj] at e

lemma ShiftFamily.at_move (h : ShiftFamily l N T) (hb : b < 2) (hj : j < 2) :
    BlockShear (2*l) N (ShiftControl l b (1-b) (1+j)) (T (shearCode b j)) := by
  simpa only [shiftCode,mul_zero,add_zero,shearCode] using h.at_code hb hj 0

lemma ShiftFamily.same_move (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hb : b < 2) (hj : j < 2) (i : V) (hy : y < N) :
    T (shiftCode b j i) y = T (shearCode b j) y := by
  have e := h.at_code hb hj i _ hy
  have m := h.at_move hb hj _ hy
  exact word_ext hn e.1 m.1 (fun t ht => (e.2 t ht).trans (m.2 t ht).symm)

theorem ShiftFamily.group_sum (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hb : b < 2) (hj : j < 2) (hy : y < N) (r : V → V → V) :
    total (l-2) (fun i => moved l T r (shiftCode b j i) y) =
      laneSum l r b (T (shearCode b j) y) := by
  apply congrArg (total (l-2))
  funext i
  rw [moved,sourceAxis,low_lane hb,low_source hb hj,h.same_move hn hb hj i hy]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
