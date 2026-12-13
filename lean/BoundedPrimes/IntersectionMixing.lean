import BoundedPrimes.LabelBudget

/-! Equation (14) for any two path families with the stated walk recurrence and a definable exposure of the two uniform labels. -/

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

variable {C : V → Prop}

theorem intersection_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (lb : Brief b) (lm : Brief m) :
    let L := 256*J
    ∃ (T : V → V → V) (d e σ ρ : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ α β P Q (A C : V → Prop) (C₁ C₂ : V → V → Prop),
      UniformPair b m α β → WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      (∀ y < N, P 0 y = b*truthBit (A y)) → (∀ y < N, Q 0 y = b*truthBit (C y)) →
      𝚺ᴬ₀.DefinableRel C₁ → 𝚺ᴬ₀.DefinableRel C₂ →
      (∀ y < N, P L y = tally b (fun i => C₁ i y)) →
      (∀ y < N, Q L y = tally b (fun i => C₂ i y)) →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) (2*l) N (b*b*m) σ ρ G ∧
        K*(e*d*b)^2*total (b*b*m) (fun i => G i (2*l) 0) ≤
          σ*(b*b*m)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  obtain ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,_,_,ae,_,go⟩ :=
    mixed_product hn hl power hk lb
  have t := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  obtain ⟨σ,ρ,hσ,hρ,lσ,lρ,hr,mk⟩ := arbitrary_supply hn (t.mul hk) (b*b*m)
  refine ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro α β P Q A C C₁ C₂ pair p q a c d₁ d₂ pf pg
  obtain ⟨r,s,E,u,v,rate,mix⟩ := go P Q p q
  obtain ⟨G,trees⟩ := mk _ (pair.event d₁ d₂)
  refine ⟨r,s,G,⟨u.graph,?_,u.upper,u.lower⟩,⟨v.graph,?_,v.upper,v.lower⟩,trees,?_⟩
  · intro y hy
    rw [u.leaf y hy,a y hy,mul_assoc (e*d)]
  · intro y hy
    rw [v.leaf y hy,c y hy,mul_assoc (e*d)]
  · exact label_mixing hn lb lm pair d₁ d₂ trees pf pg (mul_pos hW hD) hρ hr rate mix

end FFL.FirstOrder.Arithmetic.BoundedPrimes
