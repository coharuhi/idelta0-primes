import BoundedPrimes.UniformPair

/-! Average the intersection trees over all labels. Their leaves count the two path events with their common multiplicity. -/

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

theorem FamilyTree.aggregate (l : Brief R) (dZ : 𝚺ᴬ₀.DefinableRel Z)
    (trees : FamilyTree Z n N R σ ρ G) :
    MeanTree n N (R*σ) (fun y => ρ*σ*tally R (fun i => Z i y))
      (fun j y => ρ*total R (fun i => G i j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.1.1
  have := trees.1.2
  have du : DefinableBoundedFunction₃ (fun t j y => ρ*G t j y) := by definability
  have e := l.mean_sum (v := fun t y => ρ*σ*truthBit (Z t y)) du (e := fun _ => σ)
    (by definability) (fun t ht => (trees.2 t ht).1.mean_tree)
  rw [(sum_constant R σ).total_eq] at e
  have h : (fun j y => total R (fun t => ρ*G t j y)) =
      (fun j y => ρ*total R (fun t => G t j y)) := by
    funext j y
    exact l.times (family_column trees.1 j y) ρ
  have f : (fun y => total R (fun t => ρ*σ*truthBit (Z t y))) =
      (fun y => ρ*σ*tally R (fun i => Z i y)) := by
    funext y
    exact l.times (matrix_row (matrix_flip (bit_matrix Z)) y) _
  exact h ▸ f ▸ e

lemma MeanLE.rescale (p : MeanLE n N w E f g) (c : V) :
    MeanLE n N (c*w) (c*E) f g := by
  obtain ⟨_,u,_,_,_,_,t,s,l,h,rfl⟩ := p
  refine ⟨_,c*u,_,_,_,_,t.scale c,s.scale c,?_,?_,?_⟩
  · intro y hy
    rw [mul_assoc c w,mul_assoc c w,← mul_add,← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left h
  · grind only

theorem label_tree (lb : Brief b) (lm : Brief m) (pair : UniformPair b m α β)
    (d₁ : 𝚺ᴬ₀.DefinableRel C₁) (d₂ : 𝚺ᴬ₀.DefinableRel C₂)
    (trees : FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) n N (b*b*m) σ ρ G)
    (pf : ∀ y < N, f y = tally b (fun i => C₁ i y))
    (pg : ∀ y < N, g y = tally b (fun i => C₂ i y)) (w M : V) :
    MeanTree n N (8*w*M^2*(b*b*m*σ))
      (fun y => ρ*σ*m*w*(8*(M*f y)*(M*g y)))
      (fun j y => 8*w*M^2*(ρ*total (b*b*m) (fun i => G i j y))) := by
  have e := (FamilyTree.aggregate ((lb.mul lb).mul lm) (pair.event d₁ d₂) trees).scale (8*w*M^2)
  refine ⟨e.graph,?_,e.upper,e.lower⟩
  intro y hy
  rw [e.leaf y hy,pair.hits lb lm d₁ d₂ y,pf y hy,pg y hy]
  grind only

end FFL.FirstOrder.Arithmetic.BoundedPrimes
