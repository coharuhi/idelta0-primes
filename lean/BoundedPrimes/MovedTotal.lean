import BoundedPrimes.LaneSums

/-! Compare a sum over all four shifted families with two copies of the unshifted interior sum. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


lemma interior_size (hn : Exponential (2*l) N) (hl : 2 ≤ l) :
    Brief (2 : V) ∧ Brief (l-2) := by
  have x := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have s : Brief l := x.mono (by rw [two_mul]; exact le_self_add)
  exact ⟨s.mono hl,s.mono (sub_le_self _ _)⟩

theorem ShiftFamily.moved_total (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hy : y < N) (dr : DefinableBoundedFunction₂ r) :
    vectorSum (shiftLength l) (moved l T r) y =
      (laneSum l r 0 (T (shearCode 0 0) y)+laneSum l r 0 (T (shearCode 0 1) y)) +
      (laneSum l r 1 (T (shearCode 1 0) y)+laneSum l r 1 (T (shearCode 1 1) y)) := by
  obtain ⟨s,t⟩ := interior_size hn hl
  have e := four_groups s t (matrix_row (matrix_flip (h.moved_def dr)) y)
  exact e.trans (congrArg₂ (·+·)
    (congrArg₂ (·+·) (h.group_sum hn zero_lt_two zero_lt_two hy r)
      (h.group_sum hn zero_lt_two one_lt_two hy r))
    (congrArg₂ (·+·) (h.group_sum hn one_lt_two zero_lt_two hy r)
      (h.group_sum hn one_lt_two one_lt_two hy r)))

theorem ShiftFamily.total_compare (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (dr : DefinableBoundedFunction₂ r) (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ a)
    (short : Brief ((l-2)*a)) (room : (l-2)*a*(2*l+1) ≤ R) :
    let E := (l-2)*a*D
    Compared (2*l) N (4*E) (4*(2*l*(2*l*(E+E))))
      (fun y => W*D*(2*interior l r y)) (fun y => W*D*vectorSum (shiftLength l) (moved l T r) y) := by
  have t := (interior_size hn hl).2
  let E := (l-2)*a*D
  have one (b j : V) (hb : b < 2) (hj : j < 2) :
      Compared (2*l) N E (2*l*(2*l*(E+E))) (fun y => W*D*laneSum l r b y)
        (fun y => W*D*laneSum l r b (T (shearCode b j) y)) := by
    have hc : 1-b < 2 := (sub_le_self _ _).trans_lt one_lt_two
    have ne : b ≠ 1-b := by
      rw [← one_add_one_eq_two,lt_succ_iff_le] at hb
      rcases le_one_iff_eq_zero_or_one.mp hb with e | e <;> simp [e]
    exact grid_chain fam hn short room (shift_block hb hc ne l (1+j) N).stable inferInstance
      (lane_defined t dr b) (fun _ hy => lane_bound t dr hb cap hy) (h.at_move hb hj)
  have e := ((one 0 0 zero_lt_two zero_lt_two).add (one 0 1 zero_lt_two one_lt_two)).add
    ((one 1 0 one_lt_two zero_lt_two).add (one 1 1 one_lt_two one_lt_two))
  have four (x : V) : 4*x = x+x+(x+x) := by grind
  change Compared _ _ (4*E) _ _ _
  rw [four E,four (2*l*(2*l*(E+E)))]
  apply e.congr
  · intro y _
    unfold interior
    grind
  · intro y hy
    rw [h.moved_total hn hl hy dr]
    simp only [mul_add]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
