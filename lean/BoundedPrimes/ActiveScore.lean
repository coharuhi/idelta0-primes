import BoundedPrimes.ScoreAlignment
import BoundedPrimes.TestCorrelation

/-! Numerical scores on active columns and the least qualifying polynomial as a function of its parameter. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


theorem active_pass (G H : V → Prop) (Q : V → V) (L : V → Prop)
    (pass : L j → F.Score G H w m P K n D y q (Q j)) :
    D*total (testSize p) (fun i =>
      activeBit L (fun i k => F.Event H G w m P K n y q (Q k) i) i j) +
      testSize p*truthBit (L j) ≤
    D*total (testSize p) (fun i =>
      activeBit L (fun i k => F.Event G H w m P K n y q (Q k) i) i j) := by
  by_cases e : L j
  · obtain ⟨a,b,ha,hb,le⟩ := pass e
    rw [active_total e, active_total e,show (truthBit (L j) : V) = 1 by simp [truthBit,e],_root_.mul_one]
    unfold tally
    rwa [Sums.total_eq ha,Sums.total_eq hb]
  · rw [inactive_total e,inactive_total e]
    simp [truthBit,e]

end WordField

theorem DecoderScale.competitors (S : DecoderScale X C d s w p K) (F : WordField p)
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (y q a : V) :
    let L := fun t => F.Competitor G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a (1+t)
    𝚺ᴬ₀.DefinablePred L ∧ ∃ Q : V → V, DefinableBoundedFunction₁ Q ∧
      ∀ j, L j → Q j < K ∧ Q j ≠ a ∧
        F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q (Q j) ∧
        F.Common w K (curveDegree s+1) a (Q j) (1+j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ds := S.score_defined F G H y
  let R := fun j e => e ≠ a ∧
    F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q e ∧
    F.Common w K (curveDegree s+1) a e (1+j)
  have dr : 𝚺ᴬ₀.DefinableRel R := by unfold R; definability
  have exist_def {T : V → V → Prop} (dT : 𝚺ᴬ₀.DefinableRel T) :
      𝚺ᴬ₀.DefinablePred (fun j => ∃ a < K, T j a) := by definability
  exact ⟨exist_def dr,choose_first_hit dr K⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
