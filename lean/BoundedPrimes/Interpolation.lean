import BoundedPrimes.GridMessage
import BoundedPrimes.TensorInterpolation

/-! Section 5.1 at the decoder scale. For every word table the encoder exists before any predictor is given. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p X s w K : V} {C d : ℕ}

lemma DecoderScale.grid_room (S : DecoderScale X C d s w p K) :
    GridRoom p w K (curveDegree s) s := by
  refine ⟨⟨S.alphabet,S.power⟩,zero_lt_one.trans S.grid.1,S.grid_small,?_⟩
  have large : (1 : V) ≤ 64 := by simp
  have le : s-1 ≤ curveDegree s := le_mul_of_one_le_left (Arithmetic.zero_le _) large
  exact (sub_add_self_of_le S.grid.1.le).symm.le.trans (add_le_add_left le 1)

lemma tensor_degree_full (s : V) : tensorDegree s 32 = curveDegree s := by
  have e : (32 : V)*2 = 64 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : V)) (by decide : 32*2 = 64)
  rw [tensorDegree, Nat.cast_ofNat, ← mul_assoc, e, curveDegree]

theorem DecoderScale.interpolation (S : DecoderScale X C d s w p K) (F : WordField p) :
    F.Interpolation X C s w K (gridLocation s p 32) := by
  intro B _ Y dY table
  obtain ⟨msg,bmsg,dmsg,lt,bits⟩ := grid_message F table
  obtain ⟨g,T⟩ := tensor_exists (m := (32 : V)) S.grid_room F lt 32
    (by simp) (tensor_degree_full s).le
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := T.bound
  have := T.formula
  have dg : DefinableBoundedFunction₁ (fun x => g 0 x) := by definability
  have hP : Exponential (w*32) (p^32) := by
    simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32
  have loc {i : V} (hi : i < s^32) := grid_location S.alphabet S.grid_room.positive S.grid_small 32 hi
  refine ⟨g 0,dg.1,dg.2,fun x _ => T.small 0 x,fun _ hi => (loc (hi.trans S.capacity)).1,
    ?_,fun _ _ q _ => T.restriction S.alphabet hP _ q⟩
  intro i hi l hl y hy
  let b := messageLength X C
  have li : i*b+l < (b+1)*b := by
    rw [add_mul,one_mul]
    exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right hi) hl
  have bound := li.trans S.capacity
  have read := T.grid 0 _ _ bound (loc bound).2
  rw [zero_mul,zero_add] at read
  rw [read]
  exact bits i hi l hl y hy

end FFL.FirstOrder.Arithmetic.BoundedPrimes
