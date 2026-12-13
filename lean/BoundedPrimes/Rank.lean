import BoundedPrimes.Counting

/-!
For the positions selected by a mask, the prefix count of ones gives
a bijection with an initial segment. The rank is zero-based.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X w M m i j u : V} {r : V → V}

def MaskRank (w m : V) (r : V → V) : Prop := Running w (fun i => digit i m) r

theorem mask_ranks (h : CountRoom X a) (hw : w ≤ (log X)^a) (M : V) :
    ∃ R : V → V → V, Bounded₂ R ∧ 𝚺ᴬ₀.DefinableFunction₂ R ∧ ∀ m < M, MaskRank w m (R m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (fun m i : V => digit i m) := by definability
  have := d.1
  have := d.2
  obtain ⟨R, b, dR, spec⟩ := uniform_sums (f := fun m i => digit i m) (m := M)
    h.pos (c := 0) (cutoff_step h.cutoff_le) hw
    (fun m _ i _ => by simpa using lt_of_le_of_lt (digit_le_one i m) h.large)
  exact ⟨R, b, dR, fun m hm => (spec m hm).1⟩

lemma MaskRank.bound (h : MaskRank w m r) : r w ≤ w := by
  have run : Running w (fun i => digit i m) r := h
  simpa using run.sums.bound (b := 1) (fun i _ => digit_le_one i m)

lemma MaskRank.strict (h : MaskRank w m r) (lt : i < j) (hj : j ≤ w)
    (hit : digit i m = 1) : r i < r j := by
  have run : Running w (fun i => digit i m) r := h
  apply succ_le_iff_lt.mp
  rw [← hit, ← run.next i (lt_of_lt_of_le lt hj)]
  exact run.mono (succ_le_iff_lt.mpr lt) hj

lemma MaskRank.injective (h : MaskRank w m r) (hi : i < w) (hj : j < w)
    (ei : digit i m = 1) (ej : digit j m = 1) (eq : r i = r j) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · exact ((h.strict l hj.le ei).ne eq).elim
  · exact e
  · exact ((h.strict l hi.le ej).ne eq.symm).elim

theorem MaskRank.surjective (h : MaskRank w m r) (hu : u < r w) :
    ∃ i < w, digit i m = 1 ∧ r i = u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have run : Running w (fun i => digit i m) r := h
  have := run.bounded
  have := run.formula
  suffices ∀ j ≤ w, u < r j → ∃ i < j, digit i m = 1 ∧ r i = u from this w le_rfl hu
  intro j
  induction j using ISigma0.succ_induction
  · definability
  case zero => simp [run.zero]
  case succ j ih =>
    intro hj hj'
    have lt := succ_le_iff_lt.mp hj
    by_cases earlier : u < r j
    · obtain ⟨i, hi, hit⟩ := ih lt.le earlier
      exact ⟨i, hi.trans (lt_add_one _), hit⟩
    rw [run.next j lt] at hj'
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j m) with bit | bit
    · rw [bit, add_zero] at hj'
      exact (earlier hj').elim
    · rw [bit] at hj'
      exact ⟨j, lt_add_one _, bit, le_antisymm (le_of_not_gt earlier) (lt_succ_iff_le.mp hj')⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
