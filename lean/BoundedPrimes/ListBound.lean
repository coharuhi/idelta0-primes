import BoundedPrimes.ActiveScore
import BoundedPrimes.Repetitions

/-! The second local bound of §5.2. Only a short list indexed by nonzero parameters is ever counted. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S


theorem list_bound : F.ListBound X d s w K := by
  intro G H dg dh y q a ha
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let L := fun j => F.Competitor G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a (1+j)
  obtain ⟨dl,Q,dq,pick⟩ := S.competitors F G H y q a
  have dL : 𝚺ᴬ₀.DefinablePred L := dl
  have cnt : CountOf (p-1) L (tally (p-1) L) := S.tail_brief.choose_count L
  have := dq.1
  have := dq.2
  have du : 𝚺ᴬ₀.DefinableRel (fun i j => F.Minus w K (curveDegree s+1) (Q j) i) := by definability
  have dv : 𝚺ᴬ₀.DefinableRel (fun i j => ¬ F.Minus w K (curveDegree s+1) (Q j) i) := by definability
  have da : 𝚺ᴬ₀.DefinableRel (fun i j =>
      F.Event G H w 32 (p^32) K (curveDegree s+1) y q (Q j) i) := by definability
  have db : 𝚺ᴬ₀.DefinableRel (fun i j =>
      F.Event H G w 32 (p^32) K (curveDegree s+1) y q (Q j) i) := by definability
  apply list_cancel F.pow.pos (tail_positive F.closed.size) S.list_room
  exact S.test_brief.list_inequality S.tail_brief (active_def dL du) (active_def dL dv)
    (active_def dL da) (active_def dL db) cnt
    (F.score_alignment S.alphabet S.point_power S.power S.tail_brief dL cnt Q dq G H y q)
    (fun j _ => F.active_pass G H Q L (fun hj => (pick j hj).2.2.1))
    (fun j _ => S.column_cap F dq ha dL cnt
      (fun k hk => ⟨(pick k hk).1,(pick k hk).2.1,(pick k hk).2.2.2⟩) j)

end DecoderScale

end FFL.FirstOrder.Arithmetic.BoundedPrimes
