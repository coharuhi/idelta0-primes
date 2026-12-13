import BoundedPrimes.PassSchema

/-! Query a position using only the parameters of the first design.
The chosen list is a bounded witness inside the formula. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q w n B e z : V}

def positionFormula (a : ℕ) : ArithmeticSemiformula ℕ 9 :=
  “X k Q w n e j i y. ∃ B <⁺ X, ∃ z < X, !(chosenFormula a) X k Q w n e B z ∧
    ∃ r <⁺ z, !symbolFormula r (k*w) B z j ∧
      ∃ s <⁺ r, !symbolFormula s k Q r i ∧ y = i*Q+s”

theorem position_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (positionFormula a) := by
  simp [positionFormula, chosen_bounded, symbol_bounded]

theorem eval_positionFormula (room : CountRoom X a) (short : w ≤ (log X)^a)
    (chosen : Chosen X k Q w n e B z) (j i y : V) (env : ℕ → V) :
    (positionFormula a).Eval ![X,k,Q,w,n,e,j,i,y] env ↔ y = wordSets k Q w B z j i := by
  have lt : z < X := by
    obtain ⟨_, l, _, hz⟩ := chosen.2.2.1
    exact lt_of_lt_of_le hz l
  simp [positionFormula, Semiformula.eval_substs, Matrix.comp_vecCons'',
    eval_chosenFormula room short, eval_symbolFormula, slot_le, wordSets, graphSet]
  constructor
  · rintro ⟨C, _, v, _, hit, eq⟩
    obtain ⟨rfl, rfl⟩ := chosen.unique hit
    exact eq
  · intro eq
    exact ⟨B, chosen.1, z, lt, chosen, eq⟩

/-- Inputs of the first pass made available at one common scale. -/
structure InitialPass (X k Q n w e B z S N : V) (a : ℕ) : Prop where
  room : CountRoom X a
  chosen : Chosen X k Q w n e B z
  design : Design n w (w*Q) e (wordSets k Q w B z)
  seed : Exponential (w*Q) S
  short : S ≤ (log X)^a
  output : Exponential n N
  output_le : N ≤ X
  width : w ≤ (log X)^a
  masks : ∃ M ≤ S, Exponential w M

/-- The mask space and output space are supplied by available powers. -/
theorem initial_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    ∃ B z S N, InitialPass X (firstBits K : V) (firstAlphabet K : V) n w
      (ceilingLog (log X)/4) B z S N (2*firstScale K) := by
  obtain ⟨room, sz⟩ := first_design K big base wide hn size
  have pos : 0 < (firstBits K : V) := by
    simp only [firstBits, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  have hq := standard_power (V := V) (firstBits K)
  obtain ⟨short, B, _, z, _, chosen, _⟩ := choose_design room pos hq sz
  obtain ⟨S, ps, ls⟩ := sz.seeds
  obtain ⟨U, lu, pu, _⟩ := log_pos room.pos
  obtain ⟨N, ⟨ln, pn⟩, _⟩ := power_initial_segment pu (cube_lengths hn size).1
  obtain ⟨M, ⟨lm, pm⟩, _⟩ := power_initial_segment ps (le_mul_self_of_pos_right hq.range_pos)
  exact ⟨B, z, S, N, room, chosen, chosen.design hq, ps, ls, pn, ln.trans lu,
    short, M, lm, pm⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
