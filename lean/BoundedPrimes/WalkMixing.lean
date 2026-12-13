import BoundedPrimes.PathPermutation

/-! The averaged intersection bound (14) with the concrete permutations and no recurrence assumptions. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

theorem walk_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (pw : Pow2 J) (power : Exponential J K) (hk : Brief K) :
    let L := 256*J
    ∃ (b : V) (F : WordField b) (T : V → V → V) (W : V → V → V → V) (d e σ ρ : V),
      Exponential (4*L) b ∧ Brief b ∧ ShiftFamily l N T ∧ WordPaths hn L T W ∧
      (∀ z, PermutationGraph N (fun y x => W z L x = y)) ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ c < b, ∀ i < c, ∀ j < c, i ≠ j →
      ∀ A C : V → Prop, 𝚺ᴬ₀.DefinablePred A → 𝚺ᴬ₀.DefinablePred C →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun z y => A (W (F.walkWord i z) L y) ∧ C (W (F.walkWord j z) L y))
          (2*l) N (b*b) σ ρ G ∧
        K*(e*d*b)^2*total (b*b) (fun z => G z (2*l) 0) ≤
          σ*(b*b)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨b,F,T,d,e,σ,ρ,hb,lb,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,go⟩ :=
    curve_mixing hn hl pw power hk
  obtain ⟨W,paths⟩ := prescribed_walks hn sh hb
  have := paths.graph.1
  have := paths.graph.2
  refine ⟨b,F,T,W,d,e,σ,ρ,hb,lb,sh,paths,fun z => paths.permutation sh z le_rfl,
    hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro c hc i hi j hj ne A C dA dC
  exact go c hc i hi j hj ne _ _ A C (fun z y => A (W z (256*J) y))
    (fun z y => C (W z (256*J) y))
    (paths.test sh hb lb dA) (paths.test sh hb lb dC)
    (fun _ hy => paths.count_zero _ _ hy) (fun _ hy => paths.count_zero _ _ hy)
    (by definability) (by definability) (fun _ _ => rfl) (fun _ _ => rfl)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
