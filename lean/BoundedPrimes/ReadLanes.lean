import BoundedPrimes.MovePlan

/-! The interleaved cube has the even bits of the first polynomial and odd bits of the second. Higher coefficients are invisible. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

def ReadLanes (l N K x y : V) : Prop :=
  y < N ∧ ∀ i < l, digit (2*i) y = digit i (x%K) ∧ digit (1+2*i) y = digit i (x/K)

instance read_lanes_defined (l N K : V) : 𝚺ᴬ₀.DefinableRel (ReadLanes l N K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadLanes
  definability

lemma parity_cases (hi : i < 2*l) :
    ∃ j < l, i = 2*j ∨ i = 1+2*j := by
  have lj : i/2 < l := div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  refine ⟨i/2,lj,?_⟩
  have eq := (div_add_mod i 2).symm
  rcases mod_two i with e|e
  · exact .inl (by rwa [e,add_zero] at eq)
  · exact .inr (by rwa [e,add_comm] at eq)

theorem read_lanes (hn : Exponential (2*l) N) (K x : V) :
    ∃! y, ReadLanes l N K x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => (i%2 = 0 ∧ digit (i/2) (x%K) = 1) ∨ (i%2 = 1 ∧ digit (i/2) (x/K) = 1)
  have d : 𝚺ᴬ₀.DefinablePred P := by unfold P; definability
  obtain ⟨y,⟨hy,bits⟩,_⟩ := bit_comprehension (P := P) hn
  have g : ReadLanes l N K x y := by
    refine ⟨hy,?_⟩
    intro i hi
    have up := pack_lt one_lt_two hi
    constructor
    · apply digit_same
      rw [bits _ (mul_lt_mul_of_pos_left hi zero_lt_two)]
      unfold P
      rw [mod_mul_self_right,div_mul_right _ zero_lt_two]
      simp
    · apply digit_same
      rw [bits _ up]
      unfold P
      rw [low_pack (one_lt_two : (1 : V) < 2),high_pack (one_lt_two : (1 : V) < 2)]
      simp
  refine ⟨y,g,?_⟩
  intro z gz
  apply word_ext hn gz.1 hy
  intro i hi
  obtain ⟨j,hj,e|e⟩ := parity_cases hi
  · rw [e,(gz.2 j hj).1,(g.2 j hj).1]
  · rw [e,(gz.2 j hj).2,(g.2 j hj).2]

theorem load_lanes (hb : Exponential l B) (fit : B ≤ K) (y : V) :
    ∃ x < K*K, DegreeRoom K l 0 x ∧ ∀ i < l,
      digit (2*i) y = digit i (x%K) ∧ digit (1+2*i) y = digit i (x/K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun i => digit (2*i) y = 1) := by definability
  have e : 𝚺ᴬ₀.DefinablePred (fun i => digit (1+2*i) y = 1) := by definability
  obtain ⟨u,⟨hu,f⟩,_⟩ := bit_comprehension (P := fun i => digit (2*i) y = 1) hb
  obtain ⟨v,⟨hv,g⟩,_⟩ := bit_comprehension (P := fun i => digit (1+2*i) y = 1) hb
  refine ⟨_,pack_lt (hu.trans_le fit) (hv.trans_le fit),?_⟩
  unfold DegreeRoom
  rw [low_pack (hu.trans_le fit),high_pack (hu.trans_le fit),mul_zero,add_zero]
  exact ⟨⟨B,fit,hb,hu,hv⟩,fun i hi => ⟨digit_same (f i hi).symm,digit_same (g i hi).symm⟩⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
