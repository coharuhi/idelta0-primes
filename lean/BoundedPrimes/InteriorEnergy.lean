import BoundedPrimes.ShiftDiagonal
import BoundedPrimes.ShiftEnergy

/-! Compare the full shifted square with twice the unshifted interior diagonal, with explicit costs in numerator units. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma apart_reverse {a x y : V} (h : ¬ Apart a x y) : ¬ Apart a y x :=
  fun e => h (Or.symm e)

lemma apart_pad {a x y : V} (z : V) (h : ¬ Apart a x y) : ¬ Apart a (z+x) (z+y) := by
  have t : ¬ Apart (0 : V) z z := by simp [Apart]
  simpa only [zero_add] using apart_add t h

theorem ShiftFamily.interior_energy (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) (dr : DefinableBoundedFunction₂ r)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ b)
    (fam : TestSupply (2*l) N R D W) (lb : Brief (b*b+b*b))
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let k := shiftLength l
    let q := siblingValues hn r
    let P := moved l T r
    let Q := moved l T q
    let E := (b*b+b*b)*D
    let J := (l-2)*(b*b+b*b)*D
    let cost := 4*(2*l*(2*l*(J+J))) + 2*l*(4*J+k*E)
    ∃ a s t u,
      MeanTree (2*l) N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) a ∧
      MeanTree (2*l) N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree (2*l) N (4*J) (fun y => W*D*(2*interior l (plusSq r q) y)) t ∧
      MeanTree (2*l) N (4*J) (fun y => W*D*(2*interior l (minusSq r q) y)) u ∧
      SuffixOnly (2*l) N a ∧ SuffixOnly (2*l) N s ∧
      SuffixOnly (2*l) N t ∧ SuffixOnly (2*l) N u ∧
      ¬ Apart (cost+k*(k*(2*l*(E+E)))+cost)
        (a (2*l) 0 + u (2*l) 0) (s (2*l) 0 + t (2*l) 0) := by
  obtain ⟨a,s,t,u,ha,hs,ht,hu,sa,ss,_,_,eq⟩ := h.energy hn hl hr dr cap fam lb room
  obtain ⟨⟨t',_,ht',vt,st',_,et⟩,⟨u',_,hu',vu,su',_,eu⟩⟩ :=
    h.diagonal_compare hn hl fam dr (sibling_graph hn dr) cap
      (fun i hi y _ => cap i hi _ (flipAt_spec hn i y).1) ((interior_size hn hl).2.mul lb) space
  have left := apart_join eu (vu.compare_exact hu hn (fun _ _ => rfl))
  have right := apart_join et (vt.compare_exact ht hn (fun _ _ => rfl))
  exact ⟨a,s,t',u',ha,hs,ht',hu',sa,ss,st',su',
    apart_join (apart_join (apart_pad _ left) eq) (apart_pad _ (apart_reverse right))⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
