import BoundedPrimes.WalkMixing

/-! Every move on a large cube reduces to the same move on a smaller cube, including the boundary flips. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

lemma reduce_control (hm : Exponential (2*r) M) (le : r ≤ l)
    (ha : a < 2) (hi : i < r) (hc : c < 2) (hd : d < 2) (s y : V) :
    ShiftControl r c d s (a+2*i) (y%M) ↔ ShiftControl l c d s (a+2*i) y := by
  rw [reverse_control ha hi hc hd,reverse_control ha (hi.trans_le le) hc hd]
  have bit : 1-d < 2 := (sub_le_self _ _).trans_lt one_lt_two
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨j,hj,eq,g⟩
    rw [digit_mod_field hm (pack_lt bit hj)] at g
    exact ⟨j,hj.trans_le le,eq,g⟩
  · rintro ⟨j,_,eq,g⟩
    have hj : j < r := (le_self_add.trans_eq eq.symm).trans_lt hi
    exact ⟨j,hj,eq,by rw [digit_mod_field hm (pack_lt bit hj),g]⟩

lemma reduce_mask (hm : Exponential (2*r) M) (le : r ≤ l) (hi : i < 2*r) (a y : V) :
    LetterMask r a (y%M) i ↔ LetterMask l a y i := by
  unfold LetterMask
  split
  · exact Iff.rfl
  split
  · obtain ⟨j,hj,eq|eq⟩ := parity_cases hi
    · rw [eq,← zero_add (2*j)]
      exact reduce_control hm le zero_lt_two hj (lane_range _) (across_range _) _ _
    · rw [eq]
      exact reduce_control hm le one_lt_two hj (lane_range _) (across_range _) _ _
  exact Iff.rfl

theorem reduce_letter (hn : Exponential (2*l) N) (hm : Exponential (2*r) M)
    (big : ShiftFamily l N T) (small : ShiftFamily r M U) (le : r ≤ l)
    (a : V) (hy : y < N) : letter hn T a y % M = letter hm U a (y%M) := by
  have left := letter_value hn big hy a
  have right := letter_value hm small (mod_lt y hm.range_pos) a
  apply word_ext hm (mod_lt _ hm.range_pos) right.1
  intro i hi
  rw [digit_mod_field hm hi,left.2 _ (hi.trans_le (Arithmetic.mul_le_mul_left le)),right.2 _ hi,
    digit_mod_field hm hi,reduce_mask hm le hi]

lemma reduce_twice (hm : Exponential (2*r) M) (hn : Exponential (2*l) N) (le : r ≤ l)
    (x : V) : x%N%M = x%M := by
  apply word_ext hm (mod_lt _ hm.range_pos) (mod_lt _ hm.range_pos)
  intro i hi
  rw [digit_mod_field hm hi,digit_mod_field hn (hi.trans_le (Arithmetic.mul_le_mul_left le)),
    digit_mod_field hm hi]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
