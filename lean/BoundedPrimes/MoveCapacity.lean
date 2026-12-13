import BoundedPrimes.ColumnIteration

/-! XOR stays within any common binary width. Each move adds at most two bits to the long words. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

lemma digit_above (hK : Exponential k K) (hx : x < K) (hi : k ≤ i) :
    digit i x = 0 := by
  unfold digit
  split
  next h =>
    obtain ⟨u,hu,he,_⟩ := h
    exact (hx.not_ge ((hK.monotone_le he hi).trans hu)).elim
  next => rfl

theorem xor_narrow (hK : Exponential k K) (hB : Exponential n B)
    (small : B ≤ K) (hx : x < B) (hy : y < B) :
    fieldAdd K x y = fieldAdd B x y := by
  obtain ⟨lt,bits⟩ := field_add_spec hK (hx.trans_le small) y
  obtain ⟨lt',bits'⟩ := field_add_spec hB hx y
  apply word_ext hK lt (lt'.trans_le small)
  intro i hi
  rw [bits i hi]
  rcases lt_or_ge i n with l|l
  · exact (bits' i l).symm
  · rw [digit_above hB hx l,digit_above hB hy l,digit_above hB lt' l]
    simp

def Operand (f : V → V) : Prop :=
  (∃ a ≤ 2, ∀ x, f x = a) ∨ (∀ x, f x = 2*x) ∨ (∀ x, f x = 2*(2*x))

lemma double_le (x : V) : x ≤ 2*x := by rw [two_mul]; exact le_self_add

lemma Operand.bound (d : Operand f) (hx : x < B) : f x < 2*(2*B) := by
  have pos := (Arithmetic.zero_le _).trans_lt hx
  have two : 2 ≤ 2*B := by simpa using
    (show 2*1 ≤ 2*B from Arithmetic.mul_le_mul_left (pos_iff_one_le.mp pos))
  have top := mul_lt_mul_of_pos_left hx zero_lt_two
  rcases d with ⟨a,ha,e⟩|e|e <;> rw [e]
  · have low := mul_lt_mul_of_pos_left (one_lt_two.trans_le two) zero_lt_two
    rw [mul_one] at low
    exact ha.trans_lt low
  · exact top.trans_le (double_le _)
  · exact mul_lt_mul_of_pos_left top zero_lt_two

theorem Operand.congr (d : Operand f) (R : ColumnSpace p w K h S) (ht : t < p)
    (hx : 2*(2*x) < K) (hy : 2*(2*y) < K) (e : SameColumns F w K h S t x y) :
    SameColumns F w K h S t (f x) (f y) := by
  have step := R.same_shift ht ((double_le _).trans_lt hx) ((double_le _).trans_lt hy) e
  rcases d with ⟨a,_,g⟩|g|g <;> rw [g,g]
  · exact R.same_self F ht a
  · exact step
  · exact R.same_shift ht hx hy step

def DegreeRoom (K k i x : V) : Prop :=
  ∃ B ≤ K, Exponential (k+2*i) B ∧ x%K < B ∧ x/K < B

instance degree_room_defined (K k : V) : 𝚺ᴬ₀.DefinableRel (DegreeRoom K k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold DegreeRoom
  definability

lemma next_degree (hb : Exponential (k+2*i) B) :
    Exponential (k+2*(i+1)) (2*(2*B)) := by
  rw [show k+2*(i+1) = k+2*i+1+1 by grind only]
  exact hb.succ.succ

lemma ColumnRoom.capacity_step (R : ColumnRoom n p w K h S r m)
    (fit : k+2*L ≤ n) (hi : i < L) (hb : Exponential (k+2*i) B) :
    2*(2*B) ≤ K :=
  (next_degree hb).monotone_le R.hk ((add_le_add_right
    (Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr hi)) _).trans (fit.trans R.length.le))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
