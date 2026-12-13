import BoundedPrimes.ShiftFamily

/-! The orthogonality identity of §7.2 for the actual four shears and all their interior differences. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {l N D W b z i j : V} {r T : V → V → V}


lemma ShiftFamily.separated (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) :
    FlipSeparated (2*l) N (shiftLength l) (moved l T r) (moved l T (siblingValues hn r)) := by
  intro i hi j hj ne
  exact shift_cancel (T := T i) (U := T j) (f := r (sourceAxis l i)) (f' := r (sourceAxis l j))
    (g := siblingValues hn r (sourceAxis l i)) (g' := siblingValues hn r (sourceAxis l j))
    (h.shear i) (h.shear j)
    (lane_range i) (across_range i) (lane_diff i) (distance_range i).1 (source_top hl hi)
    (lane_range j) (across_range j) (lane_diff j) (distance_range j).1 (source_top hl hj)
    (hr.reveal hn (axis_lt (lane_range i) (source_inside hl hi)))
    (hr.reveal hn (axis_lt (lane_range j) (source_inside hl hj)))
    (fun e => ne (shift_index_inj e.1 e.2.1 e.2.2))

theorem ShiftFamily.energy (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) (dr : DefinableBoundedFunction₂ r)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ b)
    (fam : TestSupply (2*l) N R D W) (lb : Brief (b*b+b*b))
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R) :
    let k := shiftLength l
    let P := moved l T r
    let Q := moved l T (siblingValues hn r)
    let E := (b*b+b*b)*D
    ∃ a s t u,
      MeanTree (2*l) N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) a ∧
      MeanTree (2*l) N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree (2*l) N (k*E) (fun y => W*D*diagonalSum k (plusGram k P Q) y) t ∧
      MeanTree (2*l) N (k*E) (fun y => W*D*diagonalSum k (minusGram k P Q) y) u ∧
      SuffixOnly (2*l) N a ∧ SuffixOnly (2*l) N s ∧
      SuffixOnly (2*l) N t ∧ SuffixOnly (2*l) N u ∧
      ¬ Apart (k*(k*(2*l*(E+E)))) (a (2*l) 0 + u (2*l) 0) (s (2*l) 0 + t (2*l) 0) := by
  have height := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have short : Brief (shiftLength l) := by
    have le : 2 ≤ 2*l := le_mul_of_one_le_right (Arithmetic.zero_le _) (one_lt_two.le.trans hl)
    exact (height.mono le).mul
      (height.mono (Arithmetic.mul_le_mul_left (sub_le_self l 2)))
  apply orthogonal_sum hn fam short lb room (h.moved_def dr)
    (h.moved_def (sibling_graph hn dr)) _ _ (h.separated hn hl hr)
  · exact fun i hi y hy => cap _ (axis_lt (lane_range i) (source_inside hl hi)) _
      (h.shear i y hy).1
  · exact fun i hi y _ => cap _ (axis_lt (lane_range i) (source_inside hl hi)) _
      (flipAt_spec hn _ _).1

end FFL.FirstOrder.Arithmetic.BoundedPrimes
