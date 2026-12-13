import BoundedPrimes.SuffixTree

/-! Keep a parameter in the high bits while estimating over the low bits. One formula handles every parameter. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N k K j i t y z D W X : V} {A : V → V → Prop} {r : V → V → V}


lemma low_digit (hn : Exponential n N) (hy : y < N) (hi : i < n) (t : V) :
    digit i (y+N*t) = digit i y := by
  rw [← digit_mod_field hn hi,low_pack hy]

lemma high_digit (hn : Exponential n N) (hk : Exponential k K) (hy : y < N)
    (lo : n ≤ i) (hi : i < n+k) (t : V) : digit i (y+N*t) = digit (i-n) t := by
  have eq : n+(i-n) = i := by rw [add_comm,sub_add_self_of_le lo]
  have lt : i-n < k := (add_lt_add_iff_left n).mp (by rwa [eq])
  obtain ⟨u,⟨_,hu⟩,_⟩ := power_initial_segment hk lt.le
  have h : digit (i-n) ((y+N*t)/N) = digit (n+(i-n)) (y+N*t) := by
    rw [digit_eq hu,digit_eq (hn.add_mul hu),Arithmetic.div_mul]
  rwa [high_pack hy,eq,eq_comm] at h

lemma pack_force (hn : Exponential n N) (hk : Exponential k K) (hj : j < n)
    (hy : y < N) (hz : z < N) {b : Prop} (e : Force n j y z b) (t : V) :
    Force (n+k) j (y+N*t) (z+N*t) b := by
  intro i hi
  rcases lt_or_ge i n with h | h
  · rw [low_digit hn hy h,low_digit hn hz h]
    exact e i h
  · have ne := (hj.trans_le h).ne'
    rw [high_digit hn hk hy h hi,high_digit hn hk hz h hi]
    simp [ne]

lemma pack_suffix (hn : Exponential n N) (hk : Exponential k K)
    (hy : y < N) (hz : z < N) (e : SameSuffix n j y z) (t : V) :
    SameSuffix (n+k) j (y+N*t) (z+N*t) := by
  intro i hi ge
  rcases lt_or_ge i n with h | h
  · rw [low_digit hn hy h,low_digit hn hz h]
    exact e i h ge
  · rw [high_digit hn hk hy h hi,high_digit hn hk hz h hi]

def FamilyTree (A : V → V → Prop) (n N K D W : V) (u : V → V → V → V) : Prop :=
  DefinableBoundedFunction₃ u ∧ ∀ t < K, Estimates (A t) n N D W (u t) ∧ SuffixOnly n N (u t)

theorem slice_tree (hn : Exponential n N) (hk : Exponential k K)
    (h : Estimates (fun z => A (z/N) (z%N)) (n+k) (N*K) D W r)
    (suffix : SuffixOnly (n+k) (N*K) r) :
    FamilyTree A n N K D W (fun t j y => r j (y+N*t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  refine ⟨by definability,?_⟩
  intro t ht
  have dt : DefinableBoundedFunction₂ (fun j y => r j (y+N*t)) := by definability
  refine ⟨⟨dt.1,dt.2,?_,?_,?_⟩,?_⟩
  · exact fun j hj _ hy => h.range j (hj.trans le_self_add) _ (pack_lt hy ht)
  · intro y hy
    change r 0 (y+N*t) = _
    rw [h.leaves _ (pack_lt hy ht),high_pack hy,low_pack hy]
  · intro j hj y hy l hl u hu el eu
    exact h.step j (hj.trans_le le_self_add) _ (pack_lt hy ht) _ (pack_lt hl ht) _
      (pack_lt hu ht) (pack_force hn hk hj hy hl el t) (pack_force hn hk hj hy hu eu t)
  · intro j hj y hy z hz e
    exact suffix j (hj.trans le_self_add) _ (pack_lt hy ht) _ (pack_lt hz ht)
      (pack_suffix hn hk hy hz e t)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
