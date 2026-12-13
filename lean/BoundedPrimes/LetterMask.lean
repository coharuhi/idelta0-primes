import BoundedPrimes.ReverseAxes

/-! A single symbol flips exactly the bits selected by the prescribed operand. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

open Classical in
def LetterMask (l o y i : V) : Prop :=
  if o < 4 then i = o else
  if o < 8 then ShiftControl l (lane (o-4)) (across (o-4)) (distance (o-4)) i y else False

lemma code_split (ha : a < 2) (i o : V) :
    a+2*i = o ↔ a = lane o ∧ i = o/2 := by
  constructor
  · rintro rfl
    exact ⟨(low_pack ha _).symm,(high_pack ha _).symm⟩
  · rintro ⟨rfl,rfl⟩
    rw [lane,add_comm,div_add_mod]

theorem operand_hit (hb : Exponential l B) (hi : i < l) (ha : a < 2)
    (other : ∀ j < l, digit ((1-a)+2*j) y = digit j x) (o : V) :
    digit i (pathOperand a o x) = 1 ↔ LetterMask l o y (a+2*i) := by
  unfold LetterMask pathOperand
  by_cases lo : o < 4
  · rw [ite_eq_left lo,code_split ha]
    by_cases e : a = lane o
    · rw [ite_eq_left (And.intro lo e),flip_bits hb hi lo]
      simp [e]
    · rw [ite_eq_right (fun h => e h.2),ite_eq_right (fun h => lo.not_ge h.1),digit_zero]
      simp [e]
  have big := le_of_not_gt lo
  rw [ite_eq_right (fun h => lo h.1),ite_eq_right lo]
  by_cases mid : o < 8
  · rw [ite_eq_left mid,reverse_control ha hi (lane_range _) (across_range _)]
    change _ ↔ a = across (o-4) ∧ _
    by_cases e : a = across (o-4)
    · rw [ite_eq_left (And.intro big (And.intro mid e)),shifted_bits hb hi]
      refine ⟨fun ⟨j,hj,eq,g⟩ => ⟨e,j,hj,eq,?_⟩,?_⟩
      · rw [← e,other j hj,g]
      · rintro ⟨_,j,hj,eq,g⟩
        rw [← e,other j hj] at g
        exact ⟨j,hj,eq,g⟩
    · rw [ite_eq_right (fun h => e h.2.2),digit_zero]
      simp [e]
  · rw [ite_eq_right mid,ite_eq_right (fun h => mid h.2.1),digit_zero]
    simp

open Classical in
noncomputable def letter (hn : Exponential (2*l) N) (T : V → V → V) (o y : V) :=
  if o < 4 then flipAt hn o y else if o < 8 then T (o-4) y else y

lemma letter_value (hn : Exponential (2*l) N) (sh : ShiftFamily l N T') (hy : y < N) (o : V) :
    letter hn T' o y < N ∧ ∀ i < 2*l, digit i (letter hn T' o y) = 1 ↔
      (digit i y = 1 ↔ ¬ LetterMask l o y i) := by
  unfold letter LetterMask
  by_cases lo : o < 4
  · simp only [ite_eq_left lo]
    exact flipAt_spec hn o y
  simp only [ite_eq_right lo]
  by_cases mid : o < 8
  · have d := sh.shear (o-4) y hy
    refine ⟨by rw [ite_eq_left mid]; exact d.1,?_⟩
    intro i hi
    rw [ite_eq_left mid,ite_eq_left mid,d.2 i hi]
    simp only [hi,true_and]
  · simp [mid,hy]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
