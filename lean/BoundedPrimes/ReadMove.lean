import BoundedPrimes.LetterMask

/-! Reading the low coefficients of a long move gives exactly the prescribed neighbor in the spectral calculation. -/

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

theorem read_move (hn : Exponential (2*l) N) (sh : ShiftFamily l N T')
    (hb : Exponential l B) (hK : Exponential k K) (fit : l ≤ k)
    (hx : x < K*K) (r : ReadLanes l N K x y) (z i : V) :
    ReadLanes l N K (movePair K (pathSide 0 z) (pathSide 1 z) i x)
      (letter hn T' (slot 4 16 z i) y) := by
  let o := slot 4 16 z i
  have lo := mod_lt x hK.range_pos
  have up := div_lt_of_lt_mul hx
  have a := (field_add_spec hK lo (pathOperand 0 o (x/K))).1
  obtain ⟨range,bits⟩ := letter_value hn sh r.1 o
  refine ⟨range,?_⟩
  intro j hj
  unfold movePair pathSide
  rw [low_pack a,high_pack a]
  constructor
  · have other : ∀ u < l, digit ((1-0)+2*u) y = digit u (x/K) := by
      intro u hu
      rw [sub_zero,(r.2 u hu).2]
    have g := operand_hit hb hj zero_lt_two other o
    rw [zero_add] at g
    apply digit_same
    rw [bits _ (mul_lt_mul_of_pos_left hj zero_lt_two),xor_test hK lo (hj.trans_le fit),
      (r.2 j hj).1,g]
  · have other : ∀ u < l, digit ((1-1)+2*u) y = digit u (x%K) := by
      intro u hu
      rw [Arithmetic.sub_self,zero_add,(r.2 u hu).1]
    have g := operand_hit hb hj one_lt_two other o
    apply digit_same
    rw [bits _ (pack_lt one_lt_two hj),xor_test hK up (hj.trans_le fit),
      (r.2 j hj).2,g]

theorem ColumnRoom.trace_step (R : ColumnRoom n p w K h S r m)
    (hn : Exponential (2*l) N) (sh : ShiftFamily l N T') (hb : Exponential l B)
    (fit : l+2*L ≤ n) (runs : LaneRuns K l L N B A)
    (hi : i < L) (g : PathTrace K l L N B A z y i v) :
    PathTrace K l L N B A z y (i+1) (letter hn T' (slot 4 16 z i) v) := by
  obtain ⟨x,hx,u,hu,ix,du,gu,ru,_⟩ := g
  obtain ⟨hs,ds⟩ := (path_plan z).successor R fit hi du
  have next := (runs.run z).step x i hi u hu _ hs gu ⟨hi,du,rfl⟩
  exact ⟨x,hx,_,hs,ix,ds,next,read_move hn sh hb R.hk
    (le_self_add.trans (fit.trans R.length.le)) hu ru z i,succ_le_iff_lt.mpr hi⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
