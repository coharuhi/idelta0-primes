import BoundedPrimes.RootCover
import BoundedPrimes.Cover

/-! The degree bound on agreements in §5.1, with short counting inside the model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K n a b t X : V} {d : ℕ}

theorem count_singleton (ht : t < p) : CountOf p (fun x => x = t) 1 := by
  have h := sum_single (f := fun x => (truthBit (x = t) : V)) ht
    (fun i _ ne => by simp [truthBit, ne])
  simpa only [CountOf, truthBit, ite_true] using h

/-- The canonical polynomial codes have n+1 slots even when the leading
coefficient vanishes. No external finiteness of the field is assumed. -/
theorem WordField.polynomial_agreement (F : WordField p)
    (hp : Exponential w p) (hK : Exponential (w*(n+1)) K)
    (room : CountRoom X d) (short : p ≤ (log X)^d) (hn : n ≤ (log X)^d)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ n, CountOf p (F.Common w K (n+1) a b) r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have diff : Different w p (n+1) a b := by
    by_contra nodiff
    exact ne (slot_ext hp hK ha hb (fun i hi => of_not_not fun e => nodiff ⟨i, hi, e⟩))
  obtain ⟨c, _, cover⟩ := F.root_cover hp hK le_rfl a ha b hb diff
  have defn : 𝚺ᴬ₀.DefinablePred (fun x => F.Common w K (n+1) a b x) := by definability
  obtain ⟨r, hr, _⟩ := count_exists (P := fun x => F.Common w K (n+1) a b x) room short
  let G := fun i x => x = slot w p c i
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  have bound := count_cover (G := G) (d := 1) room hn short
    (fun i _ => ⟨1, le_rfl, count_singleton (slot_lt hp c i)⟩) hr (by
      intro x hx hit
      obtain ⟨i, hi, eq⟩ := cover x hx hit
      exact ⟨i, hi, eq.symm⟩)
  exact ⟨r, by simpa using bound, hr⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
