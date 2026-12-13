import BoundedPrimes.LocalAnalysis

/-! Flatten a word table to the message bit at each grid index, filling all unused indices with zero. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p b B : V} {Y : V → V → Prop}

def MsgAt (Y : V → V → Prop) (b B i : V) : Prop :=
  i/b ≤ b ∧ ∃ y < B, Y y (i/b) ∧ digit (i%b) y = 1

instance msg_at_defined (b B : V) [𝚺ᴬ₀.DefinableRel Y] :
    𝚺ᴬ₀.DefinablePred (MsgAt Y b B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold MsgAt
  definability

theorem grid_message (F : WordField p) [𝚺ᴬ₀.DefinableRel Y] (table : WordTable Y B b) :
    ∃ msg : V → V, Bounded₁ msg ∧ 𝚺ᴬ₀.DefinableFunction₁ msg ∧ (∀ i, msg i < p) ∧
      ∀ i ≤ b, ∀ l < b, ∀ y, Y y i → (msg (i*b+l) = 1 ↔ digit l y = 1) := by
  have d := bit_defined (MsgAt Y b B)
  refine ⟨fun i => (truthBit (MsgAt Y b B i) : V),d.1,d.2,?_,?_⟩
  · intro i
    by_cases h : MsgAt Y b B i
    · simpa [truthBit,h] using F.closed.size
    · simpa [truthBit,h] using F.pow.pos
  · intro i hi l hl y hy
    obtain ⟨z,hz,ez,un⟩ := table i hi
    have eq := un y hy
    subst z
    have ok : MsgAt Y b B (i*b+l) ↔ digit l y = 1 := by
      rw [MsgAt, div_mul_add _ _ hl, mod_mul_add_of_lt _ _ hl]
      exact ⟨fun ⟨_,v,_,hv,h⟩ => by rwa [un v hv] at h,fun h => ⟨hi,y,hz,hy,h⟩⟩
    by_cases h : digit l y = 1 <;> simp [truthBit,ok,h]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
