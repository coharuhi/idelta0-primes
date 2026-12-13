import BoundedPrimes.SpectralRate

/-! Construct the input tree and discharge every space hypothesis at arbitrary short precision, with one choice of parameters before the test. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

theorem spectral_counting (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (prec : Brief a) (small : Brief b) :
    ∃ (T : V → V → V) (M E w err : V),
      ShiftFamily l N T ∧ 0 < M ∧ Brief M ∧ 0 < w ∧ Brief w ∧
      a*E ≤ M*b ∧ a*err ≤ 560*(2*l)^4*(M*b)^2*w ∧
      ∀ f : V → V, DefinableBoundedFunction₁ f → (∀ y < N, f y ≤ b) →
      ∃ P, MeanTree (2*l) N E (fun y => M*f y) P ∧ SuffixOnly (2*l) N P ∧
        (∀ i ≤ 2*l, ∀ y < N, P i y ≤ M*b) ∧
        let c := 2*P (2*l) 0
        let x := fun y => 2*(M*f y)
        MeanLE (2*l) N w err
          (fun y => 2*posNorm (x y) c + dirN hn T x y)
          (fun y => 2*negNorm (x y) c + dirP hn T x y) := by
  obtain ⟨T,sh⟩ := shift_family hn
  obtain ⟨d,u,hd,hu,ld,lu,le,base⟩ := arbitrary_supply hn prec b
  let M := u*d
  have lm : Brief M := lu.mul ld
  have bound : a*(b*d) ≤ M*b := by
    exact (Arithmetic.mul_le_mul_right le : a*(b*d) ≤ u*(b*d)).trans_eq (by unfold M; ac_rfl)
  let R := payBound (2*l*(M*b))*(2*l+1)
  obtain ⟨D,W,hD,hW,lD,lW,aw,fam⟩ := arbitrary_supply hn prec R
  refine ⟨T,M,b*d,W*D,spectralError l (M*b) D W (b*d),sh,mul_pos hu hd,lm,
    mul_pos hW hD,lW.mul lD,bound,spectral_error_bound hl bound aw,?_⟩
  intro f df cap
  obtain ⟨P,tree,suf,top⟩ := grid_test base small le_rfl df cap
  exact ⟨P,tree,suf,top,spectral_gap hn hl fam tree suf (lm.mul small) top le_rfl sh⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
