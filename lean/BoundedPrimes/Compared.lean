import BoundedPrimes.ControlledGrid

/-! Combine comparisons while preserving exact leaf values and accounting for errors of both endpoint trees. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


def Compared (n N E a : V) (f g : V → V) : Prop :=
  ∃ r s, MeanTree n N E f r ∧ MeanTree n N E g s ∧ SuffixOnly n N r ∧ SuffixOnly n N s ∧
    ¬ Apart a (r n 0) (s n 0)

lemma apart_add {x y u v : V} (h : ¬ Apart a x y) (k : ¬ Apart b u v) :
    ¬ Apart (a+b) (x+u) (y+v) := by
  have t := add_le_add (le_of_not_gt fun e => h (.inl e)) (le_of_not_gt fun e => k (.inl e))
  have w := add_le_add (le_of_not_gt fun e => h (.inr e)) (le_of_not_gt fun e => k (.inr e))
  have left : x+u ≤ y+v+(a+b) := t.trans_eq (by ac_rfl)
  have right : y+v ≤ x+u+(a+b) := w.trans_eq (by ac_rfl)
  exact fun bad => bad.elim left.not_gt right.not_gt

lemma SuffixOnly.add (h : SuffixOnly n N r) (k : SuffixOnly n N s) :
    SuffixOnly n N (fun j y => r j y+s j y) :=
  fun i hi y hy z hz e => congrArg₂ (·+·) (h i hi y hy z hz e) (k i hi y hy z hz e)

lemma Compared.add {p q : V → V} (h : Compared n N E a f g) (k : Compared n N F b p q) :
    Compared n N (E+F) (a+b) (fun y => f y+p y) (fun y => g y+q y) := by
  obtain ⟨_,_,u,v,i,j,e⟩ := h
  obtain ⟨_,_,w,t,l,r,d⟩ := k
  exact ⟨_,_,u.add w,v.add t,i.add l,j.add r,apart_add e d⟩

lemma Compared.congr {p q : V → V} (h : Compared n N E a f g)
    (left : ∀ y < N, f y = p y) (right : ∀ y < N, g y = q y) : Compared n N E a p q := by
  obtain ⟨r,s,u,v,i,j,e⟩ := h
  exact ⟨r,s,⟨u.graph,fun y hy => (u.leaf y hy).trans (left y hy),u.upper,u.lower⟩,
    ⟨v.graph,fun y hy => (v.leaf y hy).trans (right y hy),v.upper,v.lower⟩,i,j,e⟩

theorem Compared.bound (h : Compared n N E a f g) (hn : Exponential n N)
    (u : MeanTree n N F f r) (v : MeanTree n N F g s) :
    ¬ Apart (n*(F+E)+a+n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨_,_,x,y,_,_,e⟩ := h
  exact apart_join (apart_join (u.compare_exact x hn (fun _ _ => rfl)) e)
    (y.compare_exact v hn (fun _ _ => rfl))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
