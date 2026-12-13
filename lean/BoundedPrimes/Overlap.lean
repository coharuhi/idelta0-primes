import BoundedPrimes.FirstHybrid

/-! The address of an overlap packs exactly the selected bits in increasing
order, with zero padding. The ranks are computed before choosing a source bit. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s R : V → V → V} {n w t e M E j l u v a m x y : V}

def OverlapMask (s : V → V → V) (w M j l m : V) : Prop :=
  m < M ∧ ∀ i < w, digit i m = 1 ↔ Common s w j l i

def Address (s R : V → V → V) (w M e E j l u a : V) : Prop :=
  a < E ∧ ∃ m < M, OverlapMask s w M j l m ∧
    ∀ q < e, digit q a = 1 ↔
      ∃ i < w, digit i m = 1 ∧ R m i = q ∧ digit i u = 1

lemma digit_same {i j x y : V} (h : digit i x = 1 ↔ digit j y = 1) :
    digit i x = digit j y := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with l | l <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j y) with r | r <;>
    simp_all

theorem overlap_unique [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    (hm : Exponential w M) (j l : V) : ∃! m, OverlapMask s w M j l m := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴬ₀.DefinablePred (Common s w j l) := by unfold Common; definability
  exact bit_comprehension (P := Common s w j l) hm

theorem OverlapMask.small (h : OverlapMask s w M j l m) (d : Design n w t e s)
    (hj : j < n) (hl : l < j) (rank : MaskRank w m (R m)) : R m w < e := by
  obtain ⟨c, hc, count⟩ := d.small j hj l hl
  have run : Running w (fun i => digit i m) (R m) := rank
  suffices R m w = c by rwa [this]
  apply Sums.unique _ count
  apply run.sums.congr
  intro i hi
  by_cases hit : Common s w j l i
  · simp [truthBit, hit, (h.2 i hi).mpr hit]
  · have z := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
      (mt (h.2 i hi).mp hit)
    simp [truthBit, hit, z]

theorem address_unique [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R] (hm : Exponential w M)
    (he : Exponential e E) (j l u : V) : ∃! a, Address s R w M e E j l u a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨m, mask, un⟩ := overlap_unique (s := s) hm j l
  let F := fun q => ∃ i < w, digit i m = 1 ∧ R m i = q ∧ digit i u = 1
  have d : 𝚺ᴬ₀.DefinablePred F := by unfold F; definability
  obtain ⟨a, ⟨ha, bits⟩, uniq⟩ := bit_comprehension (P := F) he
  refine ⟨a, ⟨ha, m, mask.1, mask, bits⟩, ?_⟩
  rintro b ⟨hb, m', _, h', bits'⟩
  rw [un m' h'] at bits'
  exact uniq b ⟨hb, bits'⟩

theorem Address.read (h : Address s R w M e E j l u a) (hm : Exponential w M)
    (d : Design n w t e s) (hj : j < n) (hl : l < j)
    (mask : OverlapMask s w M j l m) (rank : MaskRank w m (R m))
    {i : V} (hi : i < w) (hit : Common s w j l i) :
    digit (R m i) a = 1 ↔ digit i u = 1 := by
  have := d.bounded
  have := d.formula
  obtain ⟨_, m', _, mask', bits⟩ := h
  rw [(overlap_unique (s := s) hm j l).unique mask' mask] at bits
  have bit := (mask.2 i hi).mpr hit
  rw [bits _ ((rank.strict hi le_rfl bit).trans (mask.small d hj hl rank))]
  constructor
  · rintro ⟨k, hk, hbit, eq, hk'⟩
    rwa [rank.injective hk hi hbit bit eq] at hk'
  · exact fun h => ⟨i, hi, bit, rfl, h⟩

theorem Address.earlier (h : Address s R w M e E j l u a)
    (h' : Address s R w M e E j l v a)
    (hm : Exponential w M) (d : Design n w t e s) (hj : j < n) (hl : l < j)
    (rank : ∀ m < M, MaskRank w m (R m))
    (rx : Restricted s w M x j u) (ry : Restricted s w M y j v)
    (off : Outside (s j) w t x y) (P : V → Prop) :
    OutputBit s P w M x l ↔ OutputBit s P w M y l := by
  obtain ⟨_, _, _, dep⟩ := d.earlier hj hl P M
  obtain ⟨m, lm, mask, _⟩ := h.2
  apply dep _ _ off
  intro i hi hit
  apply digit_same
  rw [← rx.2 i hi, ← ry.2 i hi, ← h.read hm d hj hl mask (rank m lm) hi hit,
    ← h'.read hm d hj hl mask (rank m lm) hi hit]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
