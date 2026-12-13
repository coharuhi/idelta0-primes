import BoundedPrimes.Word

/-! Storage for a bounded collection of computation records. A pool is a
packed sequence with no ordering or distinctness requirement. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {k Q L A m n c d x : V}

def InPool (k Q n c x : V) : Prop := ∃ i < n, slot k Q c i = x

instance pool_defined (k Q : V) : 𝚺ᴬ₀.DefinableRel₃ (InPool k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold InPool
  definability

theorem pool_single (k : V) (hx : x < Q) (v : V) :
    InPool k Q 1 x v ↔ x = v := by
  have zero : slot k Q x 0 = x := by
    rw [slot_eq (show Exponential (k*0) (1 : V) by simp), div_one, mod_eq_self_of_lt hx]
  constructor
  · rintro ⟨i, hi, e⟩
    have eq : i = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using hi : i < 0+1))
      (Arithmetic.zero_le _)
    rwa [eq, zero] at e
  · exact fun eq => ⟨0, zero_lt_one, zero.trans eq⟩

/-- Concatenation is performed by bounded comprehension from the two
old arrays. The same rule works for nonstandard lengths. -/
theorem pool_union (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : m+n ≤ L) (c d : V) :
    ∃ z < A, ∀ v, InPool k Q (m+n) z v ↔ InPool k Q m c v ∨ InPool k Q n d v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨B, lb, hb⟩ := place_exists ha le
  let F := fun i y => (i < m ∧ y = slot k Q c i) ∨ (m ≤ i ∧ y = slot k Q d (i-m))
  have df : 𝚺ᴬ₀.DefinableRel F := by unfold F; definability
  have total (i : V) (_ : i < m+n) : ∃ y < Q, F i y := by
    rcases lt_or_ge i m with l | l
    · exact ⟨_, slot_lt hq c i, Or.inl ⟨l, rfl⟩⟩
    · exact ⟨_, slot_lt hq d (i-m), Or.inr ⟨l, rfl⟩⟩
  obtain ⟨z, lz, bits⟩ := slot_pack hq hb total
  refine ⟨z, lt_of_lt_of_le lz lb, ?_⟩
  intro v
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases bits i hi with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨i, h, e.symm⟩
    · exact Or.inr ⟨i-m, (Arithmetic.tsub_lt_iff_left h).mpr (by rwa [add_comm]), e.symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have l := lt_of_lt_of_le hi (show m ≤ m+n from le_self_add)
      exact ⟨i, l, ((bits i l).resolve_right (fun h => hi.not_ge h.1)).2⟩
    · have l := add_lt_add_right hi m
      have e := ((bits (m+i) l).resolve_left (fun h => h.1.not_ge le_self_add)).2
      exact ⟨m+i, l, by rwa [add_tsub_cancel_left] at e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
