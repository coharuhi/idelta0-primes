import BoundedPrimes.WalkPair

/-! A pair of label coordinates is uniform when a definable permutation exposes the two coordinates and the remaining bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}


variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

structure UniformPair (b m : V) (α β : V → V) : Prop where
  left : DefinableBoundedFunction₁ α
  right : DefinableBoundedFunction₁ β
  expose : ∃ Z : V → V → Prop, 𝚺ᴬ₀.DefinableRel Z ∧
    (∀ i < b*b*m, ∃! j, j < b*b*m ∧ Z i j) ∧
    (∀ j < b*b*m, ∃! i, i < b*b*m ∧ Z i j) ∧
    ∀ i < b*b*m, ∀ j < b*b*m, Z i j →
      α i = (j%(b*b))%b ∧ β i = (j%(b*b))/b

lemma Brief.repeat_low (l : Brief b) (t : Brief m) (df : DefinableBoundedFunction₁ f) :
    total (b*m) (fun z => f (z%b)) = m*total b f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  rw [l.unpack t (f := fun z => f (z%b)) (q := fun _ i => f i)
    (by definability) (by definability) (fun i hi j _ => congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

theorem UniformPair.product (u : UniformPair b m α β) (lb : Brief b) (lm : Brief m)
    (df : DefinableBoundedFunction₁ f) (dg : DefinableBoundedFunction₁ g) :
    total (b*b*m) (fun i => f (α i)*g (β i)) = m*(total b f*total b g) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨Z,dZ,rows,cols,eq⟩ := u.expose
  have := u.left.1
  have := u.left.2
  have := u.right.1
  have := u.right.2
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have dd : DefinableBoundedFunction₁ (fun i => f (α i)*g (β i)) := by definability
  have l := (lb.mul lb).mul lm
  rw [← lb.product lb df dg,← (lb.mul lb).repeat_low lm (packed_product_column df dg b)]
  apply l.reindex l dZ dd rows cols
  intro i hi j hj e
  rw [(eq i hi j hj e).1,(eq i hi j hj e).2]

theorem UniformPair.hits (u : UniformPair b m α β) (lb : Brief b) (lm : Brief m)
    (d₁ : 𝚺ᴬ₀.DefinableRel C₁) (d₂ : 𝚺ᴬ₀.DefinableRel C₂) (y : V) :
    tally (b*b*m) (fun i => C₁ (α i) y ∧ C₂ (β i) y) =
      m*(tally b (fun i => C₁ i y)*tally b (fun i => C₂ i y)) := by
  have e := u.product lb lm (matrix_row (matrix_flip (bit_matrix C₁)) y)
    (matrix_row (matrix_flip (bit_matrix C₂)) y)
  refine Eq.trans ?_ e
  apply congrArg (total (b*b*m))
  funext i
  by_cases a : C₁ (α i) y <;> by_cases c : C₂ (β i) y <;> simp [truthBit,a,c]

theorem UniformPair.event (u : UniformPair b m α β)
    (d₁ : 𝚺ᴬ₀.DefinableRel C₁) (d₂ : 𝚺ᴬ₀.DefinableRel C₂) :
    𝚺ᴬ₀.DefinableRel (fun i y => C₁ (α i) y ∧ C₂ (β i) y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := u.left.1
  have := u.left.2
  have := u.right.1
  have := u.right.2
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
