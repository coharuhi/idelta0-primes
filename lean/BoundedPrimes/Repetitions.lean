import BoundedPrimes.TestCorrelation

/-! Charge all equal-polynomial repetitions in a fixed row to agreements with the true polynomial. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S


theorem column_cap {Q : V → V} (dq : DefinableBoundedFunction₁ Q) (ha : a < K)
    {L : V → Prop} {N : V} (dL : 𝚺ᴬ₀.DefinablePred L) (active : CountOf (p-1) L N)
    (pick : ∀ j, L j → Q j < K ∧ Q j ≠ a ∧ F.Common w K (curveDegree s+1) a (Q j) (1+j))
    (j : V) :
    2*(total (p-1) (innerSum (testSize p)
      (activeBit L (fun i j => F.Minus w K (curveDegree s+1) (Q j) i)) j) +
      total (p-1) (innerSum (testSize p)
      (activeBit L (fun i j => ¬ F.Minus w K (curveDegree s+1) (Q j) i)) j)) ≤
      (N*(testSize p+p*curveDegree s)+testSize p*curveDegree s)*truthBit (L j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  apply active_cap S.test_brief S.tail_brief active dL (by definability)
  intro hj
  obtain ⟨hb,ne,_⟩ := pick j hj
  obtain ⟨r,hr,cnt⟩ := S.agreement F ha hb ne.symm
  have dE : 𝚺ᴬ₀.DefinablePred (fun t => F.Common w K (curveDegree s+1) a (Q j) t) := by definability
  obtain ⟨z,hz,ct⟩ := count_tail (P := fun t => F.Common w K (curveDegree s+1) a (Q j) t)
    S.room S.field_short F.closed.size.le cnt
  refine ⟨_,z,hz.trans hr,ct,?_⟩
  intro k _ hk
  apply S.repeated_correlation F hb (pick k hk).1
  intro eq
  rw [eq]
  exact (pick k hk).2.2

lemma list_room : 2*curveDegree s*(4*(log X)^d)^2 ≤ p-1 := by
  have a := le_add_self.trans (show
    8*(4*(log X)^d)^2+2*curveDegree s*(4*(log X)^d)^2 ≤ p-1 from
      (le_mul_of_one_le_left (Arithmetic.zero_le _) (one_le_pow₀ S.high.le)).trans S.rate_room)
  exact a

end DecoderScale

end FFL.FirstOrder.Arithmetic.BoundedPrimes
