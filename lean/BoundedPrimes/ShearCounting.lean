import BoundedPrimes.ShearComparison

/-! Uniform indicator estimates and involutive block shears, with an explicit root error for any two endpoint witnesses. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V → V} {M : V → V → Prop}


lemma HasFamilies.indicator (fam : HasFamilies n N D W) (hn : Exponential n N)
    (dA : 𝚺ᴬ₀.DefinablePred A) : ∃ r, Estimates A n N D W r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u,h⟩ := fam (fun _ y => A y) (by definability)
  exact ⟨_,h.2 0 hn.range_pos⟩

theorem family_counting (C d : ℕ) (hc : 1 ≤ C) (large : (curveThreshold C d : V) ≤ log X)
    (length : n+n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N*N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      HasFamilies n N D ((log X)^d) := by
  obtain ⟨N,K,D,hn,hk,le,pos,cap,mk⟩ := uniform_counting C d hc large length
  have := hn.uniq hk
  subst K
  exact ⟨N,D,hn,le,pos,cap,mk⟩

theorem shear_counting (C d : ℕ) (hc : 1 ≤ C) (large : (curveThreshold C d : V) ≤ log X)
    (length : n+n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N*N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ (B : V → Prop) (M : V → V → Prop), 𝚺ᴬ₀.DefinableRel M → BlockControl n N B M →
      ∃ U, DefinableBoundedFunction₁ U ∧ BlockShear n N M U ∧ (∀ y < N, U (U y) = y) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A →
      ∃ r s, Estimates A n N D ((log X)^d) r ∧
        Estimates (fun y => A (U y)) n N D ((log X)^d) s ∧
        ¬ Apart ((n+2)*(n*(D+D))) ((log X)^d*r n 0) ((log X)^d*s n 0) := by
  obtain ⟨N,D,hn,le,pos,cap,fam⟩ := family_counting C d hc large length
  refine ⟨N,D,hn,le,pos,cap,?_⟩
  intro B M dM controls
  obtain ⟨U,du,act,inv⟩ := block_shear_exists hn dM controls
  refine ⟨U,du,act,inv,?_⟩
  intro A dA
  have comp {P : V → Prop} {g : V → V} (dp : 𝚺ᴬ₀.DefinablePred P)
      (dg : DefinableBoundedFunction₁ g) : 𝚺ᴬ₀.DefinablePred (fun y => P (g y)) := by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have := dg.1
    have := dg.2
    definability
  obtain ⟨r,h,_⟩ := fam.indicator hn dA
  obtain ⟨s,k,_⟩ := fam.indicator hn (comp dA du)
  exact ⟨r,s,h,k,fam.controlled hn controls.stable dM dA act h k⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
