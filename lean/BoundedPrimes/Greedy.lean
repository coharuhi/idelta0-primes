import BoundedPrimes.Cover
import BoundedPrimes.Word

/-!
Greedy packing with a bounded-definable exclusion relation. The only
long object used in the induction is the code of the chosen list.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X n d b B T i z y : V} {F : V → V → Prop}

def Separated (F : V → V → Prop) (b B i z : V) : Prop :=
  ∀ j < i, ∀ l < j, ¬F (slot b B z l) (slot b B z j)

instance separated_defined [𝚺ᴬ₀.DefinableRel F] (b B : V) :
    𝚺ᴬ₀.DefinableRel (Separated F b B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Separated
  definability

lemma Separated.push (prev : Separated F b B i z) (hb : Exponential b B)
    (ht : Exponential (b*i) T) (hz : z < T) (hy : y < B)
    (ok : ∀ l < i, ¬ F (slot b B z l) y) :
    Separated F b B (i+1) (z+T*y) := by
  obtain ⟨_, last, keep⟩ := slot_append hb ht hz hy
  intro j hj l hl
  rcases (lt_succ_iff_le.mp hj).lt_or_eq with h | rfl
  · rw [keep j h, keep l (hl.trans h)]
    exact prev j h l hl
  · rw [last, keep l hl]
    exact ok l hl

theorem greedy_list [𝚺ᴬ₀.DefinableRel F] (h : CountRoom X a)
    (hb : Exponential b B) (ht : Exponential (b*n) T)
    (hn : n ≤ (log X)^a) (short : B ≤ (log X)^a)
    (bad : ∀ x < B, ∃ u ≤ d, CountOf B (F x) u) (space : n*d < B) :
    ∃ z < T, Separated F b B n z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ i ≤ n, ∀ L ≤ T, Exponential (b*i) L →
      ∃ z < L, Separated F b B i z from this n le_rfl T le_rfl ht
  intro i
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ L _ he
    exact ⟨0, he.range_pos, fun j hj => False.elim (hj.not_ge (Arithmetic.zero_le j))⟩
  case succ i ih =>
    intro hi L _ he
    have le := (succ_le_iff_lt.mp hi).le
    obtain ⟨U, lu, pu⟩ := place_exists ht le
    obtain ⟨z, hz, prev⟩ := ih le U lu pu
    let G := fun j y => F (slot b B z j) y
    have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
    have low : i*d < B := lt_of_le_of_lt (Arithmetic.mul_le_mul_right le) space
    obtain ⟨y, hy, ok⟩ := avoid_cover (G := G) h (le.trans hn) short
      (fun j _ => bad _ (slot_lt hb z j)) low
    rw [he.uniq (next_place pu hb)]
    exact ⟨_, pack_lt hz hy, prev.push hb pu hz hy ok⟩

/-- The selected list can be fixed canonically by bounded minimization. -/
def FirstSeparated (F : V → V → Prop) (b B n T z : V) : Prop :=
  z < T ∧ Separated F b B n z ∧ ∀ y < z, ¬Separated F b B n y

instance firstSeparated_defined [𝚺ᴬ₀.DefinableRel F] (b B n T : V) :
    𝚺ᴬ₀.DefinablePred (FirstSeparated F b B n T) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FirstSeparated
  definability

theorem first_separated [𝚺ᴬ₀.DefinableRel F] (hit : ∃ z < T, Separated F b B n z) :
    ∃! z, FirstSeparated F b B n T z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun z => Separated F b B n z) := by definability
  obtain ⟨v, hv, h⟩ := hit
  obtain ⟨z, hz, least⟩ := ISigma0.least_number d (x := v) h
  have le : z ≤ v := le_of_not_gt (fun l => least v l h)
  refine ⟨z, ⟨lt_of_le_of_lt le hv, hz, least⟩, ?_⟩
  rintro y ⟨_, hy, first⟩
  exact le_antisymm (le_of_not_gt (fun l => first z l hz)) (le_of_not_gt (fun l => least y l hy))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
