import BoundedPrimes.MovedTotal

/-! Identify the shifted diagonal as the sum of four pullbacks of the component squares, then compare them with twice the interior sum. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


variable {P Q : V → V → V}

noncomputable def plusSq (P Q : V → V → V) (i y : V) := P i y*P i y + Q i y*Q i y
noncomputable def minusSq (P Q : V → V → V) (i y : V) := P i y*Q i y + Q i y*P i y

lemma square_graphs (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q) :
    DefinableBoundedFunction₂ (plusSq P Q) ∧ DefinableBoundedFunction₂ (minusSq P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  unfold plusSq minusSq
  constructor <;> definability

lemma shifted_diagonal (h : ShiftFamily l N T) (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q) (y : V) :
    let k := shiftLength l
    diagonalSum k (plusGram k (moved l T P) (moved l T Q)) y =
      vectorSum k (moved l T (plusSq P Q)) y ∧
    diagonalSum k (minusGram k (moved l T P) (moved l T Q)) y =
      vectorSum k (moved l T (minusSq P Q)) y := by
  obtain ⟨s,t⟩ := interior_size hn hl
  have lk : Brief (shiftLength l) := s.mul (s.mul t)
  obtain ⟨da,dc⟩ := square_graphs dp dq
  constructor
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def da)) y)
    intro i hi
    rw [plusGram,low_pack hi,high_pack hi]
    rfl
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def dc)) y)
    intro i hi
    rw [minusGram,low_pack hi,high_pack hi]
    rfl

theorem ShiftFamily.diagonal_compare (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q)
    (hp : ∀ i < 2*l, ∀ y < N, P i y ≤ b) (hq : ∀ i < 2*l, ∀ y < N, Q i y ≤ b)
    (short : Brief ((l-2)*(b*b+b*b))) (room : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let E := (l-2)*(b*b+b*b)*D
    let k := shiftLength l
    let cost := 4*(2*l*(2*l*(E+E)))
    Compared (2*l) N (4*E) cost (fun y => W*D*(2*interior l (plusSq P Q) y))
      (fun y => W*D*diagonalSum k (plusGram k (moved l T P) (moved l T Q)) y) ∧
    Compared (2*l) N (4*E) cost (fun y => W*D*(2*interior l (minusSq P Q) y))
      (fun y => W*D*diagonalSum k (minusGram k (moved l T P) (moved l T Q)) y) := by
  obtain ⟨da,dc⟩ := square_graphs dp dq
  have a := h.total_compare hn hl fam da (fun i hi y hy =>
    add_le_add (times_le (hp i hi y hy) (hp i hi y hy))
      (times_le (hq i hi y hy) (hq i hi y hy))) short room
  have c := h.total_compare hn hl fam dc (fun i hi y hy =>
    add_le_add (times_le (hp i hi y hy) (hq i hi y hy))
      (times_le (hq i hi y hy) (hp i hi y hy))) short room
  exact ⟨a.congr (fun _ _ => rfl) (fun y _ => congrArg (W*D*·)
      (shifted_diagonal h hn hl dp dq y).1.symm),
    c.congr (fun _ _ => rfl) (fun y _ => congrArg (W*D*·)
      (shifted_diagonal h hn hl dp dq y).2.symm)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
