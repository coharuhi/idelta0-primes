import BoundedPrimes.CharacterBalance
import BoundedPrimes.PolynomialAgreement

/-! Convert polynomial agreement into character correlation, keeping the count
as an integer. The nonzero parameter is encoded by t ↦ 1+t. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K n a b t X r : V} {d : ℕ}

lemma count_tail {P : V → Prop} [𝚺ᴬ₀.DefinablePred P] (room : CountRoom X d)
    (short : p ≤ (log X)^d) (pos : 1 ≤ p) (h : CountOf p P r) :
    ∃ k ≤ r, CountOf (p-1) (fun t => P (1+t)) k := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dt : 𝚺ᴬ₀.DefinablePred (fun t => P (1+t)) := by definability
  obtain ⟨k, hk, _⟩ := count_exists (P := fun t => P (1+t)) room ((sub_le_self p 1).trans short)
  obtain ⟨j, hj, _⟩ := count_exists (P := P) room (pos.trans short)
  have whole : CountOf (1+(p-1)) P r := by rwa [add_comm, sub_add_self_of_le pos]
  have e := sum_append whole hj hk
  exact ⟨k, e.symm ▸ (show k ≤ j+k from le_add_self), hk⟩

namespace WordField

variable (F : WordField p)

def SameChar (w K n a b t v : V) : Prop :=
  ∃ x < p, ∃ y < p, F.Evaluates w K n a t x ∧ F.Evaluates w K n b t y ∧
    F.charBit x v = F.charBit y v

instance same_char_defined (w K n : V) : 𝚺ᴬ₀.DefinableRel₄ (F.SameChar w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SameChar
  definability

theorem character_row (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : p ≤ (log X)^d) (ht : t < p) (a b : V) :
    CountOf p (F.SameChar w K n a b t) (p/2 + p/2*truthBit (F.Common w K n a b t)) := by
  obtain ⟨x, ⟨hx, ex⟩, ux⟩ := F.evaluate_unique hp hK le_rfl ht a
  obtain ⟨y, ⟨hy, ey⟩, uy⟩ := F.evaluate_unique hp hK le_rfl ht b
  have eq (v : V) : F.SameChar w K n a b t v ↔ F.charBit x v = F.charBit y v := by
    constructor
    · rintro ⟨i, hi, j, hj, ei, ej, e⟩
      rwa [ux i ⟨hi,ei⟩, uy j ⟨hj,ej⟩] at e
    · exact fun e => ⟨x, hx, y, hy, ex, ey, e⟩
  have common : F.Common w K n a b t ↔ x = y := by
    constructor
    · rintro ⟨i, hi, ei, ej⟩
      exact (ux i ⟨hi,ei⟩).symm.trans (uy i ⟨hi,ej⟩)
    · rintro rfl
      exact ⟨x, hx, ex, ey⟩
  by_cases ne : x = y
  · have all : Sums p (fun _ => 1) p := by simpa using sum_constant p 1
    have size : p/2+p/2*truthBit (F.Common w K n a b t) = p := by
      rw [show (truthBit (F.Common w K n a b t) : V) = 1 from by simp [truthBit, common, ne],
        mul_one, ← two_mul, F.pow.two_mul_div_two F.closed.size.ne']
    rw [size]
    exact all.congr (fun v _ => by simp [truthBit, eq, ne])
  · have size : p/2+p/2*truthBit (F.Common w K n a b t) = p/2 := by simp [truthBit, common, ne]
    rw [size]
    exact Sums.congr (F.character_balance room short hx hy ne) (fun v _ => by rw [eq])

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
