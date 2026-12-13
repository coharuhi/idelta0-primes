import BoundedPrimes.SumFamily

/-!
Rectangular double sums and interchange of their order. The induction
compares two definable functions on first-coordinate prefixes. No internal
sequence of all partial sums is needed.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {X m n u v : V} {f : V → V → V}

def DoubleSum (m n : V) (f : V → V → V) (u : V) : Prop :=
  ∃ r : V → V, (∀ i < m, Sums n (f i) (r i)) ∧ Sums m r u

theorem DoubleSum.unique (hu : DoubleSum m n f u) (hv : DoubleSum m n f v) : u = v := by
  obtain ⟨_, ru, su⟩ := hu
  obtain ⟨_, rv, sv⟩ := hv
  exact (su.congr (fun i hi => (ru i hi).unique (rv i hi))).unique sv

lemma cutoff_step (h : (cutoff a (c + 1) : V) ≤ log X) : (cutoff a c : V) ≤ log X := by
  have hc : cutoff a c ≤ cutoff a (c + 1) := by simp only [cutoff]; omega
  exact le_trans (Nat.cast_le.mpr hc) h

lemma short_lt (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X)^a) :
    n < X := by
  obtain ⟨_, _, _, hS, _, _, sz⟩ := sizes_exist pos
  exact lt_of_lt_of_le (sum_sizes big hn sz).1.room hS

lemma subtotal_lt (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X)^a)
    {i y : V} (hi : i ≤ n) (hy : y ≤ i * X ^ (c + 1)) :
    y < X ^ (c + 1 + 1) := by
  rw [pow_succ, mul_comm]
  exact lt_of_le_of_lt hy (mul_lt_mul_of_pos_right
    (lt_of_le_of_lt hi (short_lt pos big hn)) (pow_pos pos _))

variable [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]

theorem double_exists (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) :
    ∃! y, DoubleSum m n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨U, _, _, h⟩ := uniform_sums pos (cutoff_step big) hn small
  have d : DefinableBoundedFunction₁ (fun i => U i n) := by definability
  have := d.1
  have := d.2
  obtain ⟨y, hy, _⟩ := sum_exists (f := fun i => U i n) pos big hm
    (fun i hi => subtotal_lt pos (cutoff_step big) hn le_rfl ((h i hi).2 n le_rfl))
  have hd : DoubleSum m n f y := ⟨_, fun i hi => (h i hi).1.sums, hy⟩
  exact ⟨_, hd, fun _ e => e.unique hd⟩

/-- The sums of column prefixes obey the outer row recurrence.
Uniqueness of running sums then carries out bounded induction. -/
theorem DoubleSum.swap (h : DoubleSum m n f u)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) :
    DoubleSum n m (fun j i => f i j) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨r, hr, su⟩ := h
  have d : DefinableBoundedFunction₂ (fun j i => f i j) := by definability
  have := d.1
  have := d.2
  obtain ⟨U, _, _, hU⟩ := uniform_sums (f := fun j i => f i j) (m := n)
    pos (cutoff_step big) hm (fun j hj i hi => small i hi j hj)
  have e : DefinableBoundedFunction₂ (fun i j => U j i) := by definability
  have := e.1
  have := e.2
  obtain ⟨T, _, _, hT⟩ := uniform_sums (f := fun i j => U j i) (m := m + 1)
    pos big hn (fun i hi j hj => subtotal_lt pos (cutoff_step big) hm
      (lt_succ_iff_le.mp hi) ((hU j hj).2 i (lt_succ_iff_le.mp hi)))
  have ht (i : V) (hi : i ≤ m) : Sums n (fun j => U j i) (T i n) :=
    (hT i (le_iff_lt_succ.mp hi)).1.sums
  have dT : DefinableBoundedFunction₁ (fun i => T i n) := by definability
  have run : Running m r (fun i => T i n) := by
    refine ⟨dT.1, dT.2, ?_, ?_⟩
    · exact ((ht 0 (Arithmetic.zero_le m)).congr
        (g := fun _ => 0) (fun j hj => (hU j hj).1.zero)).unique (sum_zero n)
    · intro i hi
      apply Sums.unique (ht _ (succ_le_iff_lt.mpr hi))
      exact ((ht i hi.le).add (hr i hi)).congr (fun j hj => ((hU j hj).1.next i hi).symm)
  exact ⟨fun j => U j m, fun j hj => (hU j hj).1.sums,
    (run.sums.unique su) ▸ ht m le_rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
