import BoundedPrimes.Compared

/-! Group the four shear codes before summing over interior indices. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


lemma two_total (l : Brief (2 : V)) (df : DefinableBoundedFunction₁ f) :
    total 2 f = f 0 + f 1 := by
  obtain ⟨u,h,e⟩ := l.tot df
  have t := h.next 0 zero_lt_two
  rw [zero_add,h.zero,zero_add] at t
  have s := h.next 1 one_lt_two
  rw [one_add_one_eq_two,t] at s
  exact e.symm.trans s

noncomputable def shearCode (b j : V) := b+2*j
noncomputable def shiftCode (b j i : V) := b+2*(j+2*i)

lemma low_lane (hb : b < 2) (j i : V) : lane (shiftCode b j i) = b := low_pack hb _
lemma low_source (hb : b < 2) (hj : j < 2) (i : V) : sourceIndex (shiftCode b j i) = i := by
  rw [sourceIndex,shiftCode,high_pack hb,high_pack hj]
lemma low_distance (hb : b < 2) (hj : j < 2) (i : V) :
    distance (shiftCode b j i) = 1+j := by
  rw [distance,shiftCode,high_pack hb,low_pack hj]

lemma two_columns (s : Brief (2 : V)) (dp : DefinableBoundedFunction₂ r) (k : V)
    (l : Brief k) :
    total k (fun i => total 2 (r i)) =
    total k (fun i => r i 0) + total k (fun i => r i 1) := by
  rw [l.swap s dp]
  exact two_total s (l.family (matrix_flip dp))

theorem four_groups (s : Brief (2 : V)) (h : Brief (l-2)) (df : DefinableBoundedFunction₁ f) :
    total (shiftLength l) f =
      (total (l-2) (fun i => f (shiftCode 0 0 i)) + total (l-2) (fun i => f (shiftCode 0 1 i))) +
      (total (l-2) (fun i => f (shiftCode 1 0 i)) + total (l-2) (fun i => f (shiftCode 1 1 i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dr (m : V) : DefinableBoundedFunction₁ (fun x => f (m+2*x)) := by definability
  have dm : DefinableBoundedFunction₂ (fun i j => f (j+2*i)) := by definability
  have line (m : V) : total (2*(l-2)) (fun x => f (m+2*x)) =
      total (l-2) (fun i => f (shiftCode m 0 i)) + total (l-2) (fun i => f (shiftCode m 1 i)) := by
    have d : DefinableBoundedFunction₂ (fun i j => f (m+2*(j+2*i))) := by definability
    rw [s.pack h (dr m)]
    exact two_columns s d _ h
  unfold shiftLength
  rw [s.pack (s.mul h) df,two_columns s dm _ (s.mul h),line 0,line 1]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
