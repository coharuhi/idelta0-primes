import BoundedPrimes.WordPaths

/-! One prefix step in the walk. Extra high bits of the label cannot influence a shorter path. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma word_radix : Exponential (4 : V) 16 := by
  simpa using (four_bits (V := V))

lemma low_letter (z : V) : slot 4 16 z 0 = z%16 := by
  have h : Exponential ((4 : V)*0) 1 := by rw [mul_zero]; exact Exponential.exponential_zero_one
  rw [slot_eq h,div_one]

lemma word_reduce (hb : Exponential (4*L) b) (hi : i < L) (z : V) :
    slot 4 16 (z%b) i = slot 4 16 z i := by
  obtain ⟨u,_,hu⟩ := place_exists hb hi.le
  have eq : z%b + b*(z/b) = z := (add_comm _ _).trans (div_add_mod z b)
  have h := slot_stable hu.range_pos word_radix.range_pos
    (dvd_mul_of_dvd_left (place_dvd word_radix hu hb hi) (z/b)) (z%b)
  rw [eq] at h
  rw [slot_eq hu,slot_eq hu,h]

lemma word_tail (hb : Exponential (4*L) b) (hi : i ≤ L) (ha : a < 16) (z : V) :
    slot 4 16 (a+16*z) (i+1) = slot 4 16 z i := by
  obtain ⟨u,_,hu⟩ := place_exists hb hi
  have e : Exponential (4*(i+1)) (16*u) := by
    rw [mul_add,mul_one,add_comm]
    exact word_radix.add_mul hu
  rw [slot_eq e,slot_eq hu,Arithmetic.div_mul,high_pack ha]

namespace WordPaths

variable (paths : WordPaths hn L T W)
include paths

theorem reduce (hb : Exponential (4*L) b) (z : V) (hy : y < N) (hi : i ≤ L) :
    W (z%b) i y = W z i y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero => intro _; rw [paths.zero _ _ hy,paths.zero _ _ hy]
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [paths.step _ i lt _ hy,paths.step _ i lt _ hy,ih lt.le,word_reduce hb lt]

theorem first (sh : ShiftFamily l N T) (hb : Exponential (4*L) b) (z : V)
    (ha : a < 16) (hy : y < N) (hi : i < L) :
    W (a+16*z) (i+1) y = W z i (letter hn T a y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  let v := letter hn T a y
  have hv : v < N := (letter_value hn sh hy _).1
  change W _ _ y = W z i v
  revert hi
  induction i using ISigma0.succ_induction
  · definability
  case zero =>
    intro h
    rw [paths.step _ _ h _ hy,paths.zero _ _ hy,paths.zero _ _ hv,low_letter,low_pack ha]
  case succ i ih =>
    intro h
    have lt := (lt_add_one i).trans h
    rw [paths.step _ _ h _ hy,paths.step _ _ lt _ hv,ih lt,word_tail hb lt.le ha]

end WordPaths

end FFL.FirstOrder.Arithmetic.BoundedPrimes
