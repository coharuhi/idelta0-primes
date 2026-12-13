import BoundedPrimes.MeanTree

/-! Rule 1 of §7.1. A pointwise comparison propagates to all levels at linear cost. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma propagate_pair {l u v w : V} (left : 2*y ≤ l+u+2*E)
    (right : v+w ≤ 2*z+2*F) (lo : l ≤ v+(a+j*(E+F))) (hi : u ≤ w+(a+j*(E+F))) :
    y ≤ z+(a+(j+1)*(E+F)) := by
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  calc
    _ ≤ _ := left
    _ ≤ (v+(a+j*(E+F)))+(w+(a+j*(E+F)))+2*E := add_le_add_left (add_le_add lo hi) _
    _ = (v+w)+(2*(a+j*(E+F))+2*E) := by grind
    _ ≤ (2*z+2*F)+(2*(a+j*(E+F))+2*E) := add_le_add_left right _
    _ = _ := by grind

theorem MeanTree.compare (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hn : Exponential n N) (base : ∀ y < N, f y ≤ g y+a) (hj : j ≤ n) :
    ∀ y < N, r j y ≤ s j y + (a+j*(E+F)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := k.graph.1
  have := k.graph.2
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    intro y hy
    simpa only [h.leaf y hy,k.leaf y hy,zero_mul,add_zero] using base y hy
  case succ i ih =>
    intro y hy
    have lt := succ_le_iff_lt.mp hj
    obtain ⟨l,⟨hl,lo⟩,_⟩ := force_exists hn i y False
    obtain ⟨u,⟨hu,hi⟩,_⟩ := force_exists hn i y True
    exact propagate_pair (h.upper i lt y hy l hl u hu lo hi)
      (k.lower i lt y hy l hl u hu lo hi) (ih lt.le l hl) (ih lt.le u hu)

theorem Estimates.monotone {B : V → Prop} (h : Estimates A n N D W r)
    (k : Estimates B n N D W s) (hn : Exponential n N)
    (incl : ∀ y < N, A y → B y) (hj : j ≤ n) (hy : y < N) :
    W*r j y ≤ W*s j y + j*(D+D) := by
  have base (i : V) (hi : i < N) : W*D*truthBit (A i) ≤ W*D*truthBit (B i)+0 := by
    by_cases e : A i
    · simp [truthBit,e,incl i hi e]
    · simp [truthBit,e]
  simpa only [zero_add] using h.mean_tree.compare k.mean_tree hn base hj y hy

end FFL.FirstOrder.Arithmetic.BoundedPrimes
