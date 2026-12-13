import BoundedPrimes.ShiftTotal

/-! Sum one-step inequalities for sibling pairs and cancel the two endpoints in the model semiring. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma telescope_cancel {p q t : V} (eq : t+a = p+b)
    (close : ¬ Apart E (2*t) (p+q)) : ¬ Apart E (p+2*b) (q+2*a) := by
  have l := le_of_not_gt fun h => close (.inl h)
  have w := le_of_not_gt fun h => close (.inr h)
  have left : p+2*b ≤ q+2*a+E := by
    apply (add_le_add_iff_left p).mp
    calc
      _ = 2*(p+b) := by grind
      _ = 2*t+2*a := by rw [← eq,mul_add]
      _ ≤ p+q+E+2*a := add_le_add_left l _
      _ = _ := by ac_rfl
  have right : q+2*a ≤ p+2*b+E := by
    apply (add_le_add_iff_left p).mp
    calc
      _ = p+q+2*a := by ac_rfl
      _ ≤ 2*t+E+2*a := add_le_add_left w _
      _ = 2*(t+a)+E := by grind
      _ = _ := by rw [eq]; grind
  exact fun bad => bad.elim left.not_gt right.not_gt

theorem telescope_rows (hn : Exponential n N)
    (df : DefinableBoundedFunction₁ f) (dg : DefinableBoundedFunction₁ g)
    (step : ∀ i < n, ¬ Apart E (2*f (i+1)) (f i+g i)) :
    ¬ Apart (n*E) (total n f+2*f n) (total n g+2*f 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have l := (tree_height_short hn).mono (le_self_add : n ≤ n+1)
  have shift : DefinableBoundedFunction₁ (fun i => f (i+1)) := by definability
  have sum : DefinableBoundedFunction₁ (fun i => f i+g i) := by definability
  have c := total_close l (tree_scale_def shift 2) sum step
  rw [l.times shift,l.plus df dg] at c
  exact telescope_cancel (sum_endpoints hn df) c

lemma MeanTree.sibling (h : MeanTree n N E f r) (hn : Exponential n N)
    (hj : j < n) (hy : y < N) : ¬ Apart (2*E) (2*r (j+1) y)
      (r j y+r j (flipAt hn j y)) := by
  have e := flipAt_spec hn j y
  have same : Force n j y y (digit j y = 1) := by
    intro i hi
    by_cases q : i = j <;> simp [q]
  have opp : Force n j y (flipAt hn j y) (digit j y ≠ 1) := by
    intro i hi
    rw [e.2 i hi]
    by_cases q : i = j <;> simp [q]
  have pair {l u : V} (hl : l < N) (hu : u < N)
      (lo : Force n j y l False) (hi : Force n j y u True) :
      ¬ Apart (2*E) (2*r (j+1) y) (r j l + r j u) :=
    fun bad => bad.elim (h.upper _ hj _ hy _ hl _ hu lo hi).not_gt
      (h.lower _ hj _ hy _ hl _ hu lo hi).not_gt
  by_cases on : digit j y = 1
  · rw [add_comm (r j y)]
    simp only [on,ne_eq,not_true_eq_false] at same opp
    exact pair e.1 hy opp same
  · simp only [on,ne_eq,not_false_eq_true] at same opp
    exact pair hy e.1 same opp

theorem MeanTree.telescope (h : MeanTree n N E f r) (hr : SuffixOnly n N r)
    (hn : Exponential n N) (hy : y < N) :
    ¬ Apart (n*(2*E)) (total n (fun i => r i y)+2*r n 0)
      (total n (fun i => r i (flipAt hn i y))+2*f y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := (flipAt_defined hn).1
  have := (flipAt_defined hn).2
  rw [← hr.root hy hn.range_pos,← h.leaf y hy]
  exact telescope_rows hn (f := fun i => r i y) (g := fun i => r i (flipAt hn i y))
    (by definability) (by definability) (fun _ hi => h.sibling hn hi hy)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
