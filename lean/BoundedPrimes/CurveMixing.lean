import BoundedPrimes.ShortFields

/-! Two path words per label suffice, using one field curve for all pairs of distinct deleted blocks. -/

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

theorem curve_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (pw : Pow2 J) (power : Exponential J K) (hk : Brief K) :
    let L := 256*J
    ∃ (b : V) (F : WordField b) (T : V → V → V) (d e σ ρ : V),
      Exponential (4*L) b ∧ Brief b ∧ ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ c < b, ∀ i < c, ∀ j < c, i ≠ j →
      ∀ P Q (A C : V → Prop) (C₁ C₂ : V → V → Prop),
      WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      (∀ y < N, P 0 y = b*truthBit (A y)) → (∀ y < N, Q 0 y = b*truthBit (C y)) →
      𝚺ᴬ₀.DefinableRel C₁ → 𝚺ᴬ₀.DefinableRel C₂ →
      (∀ y < N, P L y = tally b (fun i => C₁ i y)) →
      (∀ y < N, Q L y = tally b (fun i => C₂ i y)) →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun z y => C₁ (F.walkWord i z) y ∧ C₂ (F.walkWord j z) y)
          (2*l) N (b*b) σ ρ G ∧
        K*(e*d*b)^2*total (b*b) (fun z => G z (2*l) 0) ≤
          σ*(b*b)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  obtain ⟨b,hb,lb,⟨F⟩⟩ := walk_word_space pw power hk
  have one : Brief (1 : V) := by simpa using (standard_brief (V := V) 1)
  obtain ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,go⟩ :=
    intersection_mixing hn hl power hk lb one
  refine ⟨b,F,T,d,e,σ,ρ,hb,lb,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro c hc i hi j hj ne P Q A C C₁ C₂ p q a g u v x y
  simpa only [mul_one] using
    go _ _ P Q A C C₁ C₂ (F.uniform_walk_words hc hi hj ne) p q a g u v x y

end FFL.FirstOrder.Arithmetic.BoundedPrimes
