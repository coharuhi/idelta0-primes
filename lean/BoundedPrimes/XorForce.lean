import BoundedPrimes.GridAverage

/-! Translations carry the two forced children of a word to the two children of its translate, possibly in reverse order. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma xor_involution (hn : Exponential n N) (hy : y < N) (a : V) :
    xorWord n N (xorWord n N y a) a = y := by
  have ht := (xor_bits hn hy a).1
  apply (xor_difference hn ht hy a).mpr
  have e := (xor_difference hn hy ht a).mp rfl
  exact fun i hi => (e i hi).trans ne_comm

lemma xor_unchanged {i : V} (hn : Exponential n N) (hy : y < N)
    (hi : i < n) (no : digit i a ≠ 1) : digit i (xorWord n N y a) = digit i y := by
  have ht := (xor_bits hn hy a).1
  exact (of_not_not fun h => no (((xor_difference hn hy ht a).mp rfl i hi).mpr (Ne.symm h)))

lemma xor_force (hn : Exponential n N) (hy : y < N) (hz : z < N)
    {b : Prop} (h : Force n j y z b) (a : V) :
    Force n j (xorWord n N y a) (xorWord n N z a) (b ↔ digit j a ≠ 1) := by
  intro i hi
  rw [(xor_bits hn hz a).2 i hi,(xor_bits hn hy a).2 i hi]
  have e := h i hi
  by_cases ij : i = j
  · subst i
    simp only [ne_eq,not_true_eq_false,false_and,true_and,or_false] at e ⊢
    rw [← e]
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j z) with f | f <;>
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j a) with g | g <;> simp [f,g]
  · have eq : digit i z = digit i y := by
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
        rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;>
          simp [f,g,ij] at e ⊢
    simp [ij,eq]

lemma xor_pair (hn : Exponential n N) (hy : y < N) {l u : V}
    (hl : l < N) (hu : u < N) (lo : Force n j y l False) (hi : Force n j y u True) (a : V) :
    (Force n j (xorWord n N y a) (xorWord n N l a) False ∧
     Force n j (xorWord n N y a) (xorWord n N u a) True) ∨
    (Force n j (xorWord n N y a) (xorWord n N u a) False ∧
     Force n j (xorWord n N y a) (xorWord n N l a) True) := by
  have h := xor_force hn hy hl lo a
  have g := xor_force hn hy hu hi a
  by_cases e : digit j a = 1
  · right; constructor <;> simp [e] at h g <;> assumption
  · left; constructor <;> simp [e] at h g <;> assumption

end FFL.FirstOrder.Arithmetic.BoundedPrimes
