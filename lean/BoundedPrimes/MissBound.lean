import BoundedPrimes.Deficient

/-! The first local bound of §5.2, with no interpolation or probabilistic hypothesis. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S


lemma point_brief : Brief (p^32) :=
  brief_of_bound ((pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos)
    (by decide : 32 ≤ 65)).trans S.short)

lemma score_defined (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (y : V) :
    𝚺ᴬ₀.DefinableRel (fun q a => F.Score G H w 32 (p^32) K
      (curveDegree s+1) (4*(log X)^d) y q a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : 𝚺ᴬ₀.DefinableRel (fun (_ : V) v => G v) := by definability
  have h : 𝚺ᴬ₀.DefinableRel (fun (_ : V) v => H v) := by definability
  have t := F.score_formula S.room S.test_short (fun _ v => G v) (fun _ v => H v)
    w 32 (p^32) K (curveDegree s+1) (4*(log X)^d)
  exact WordField.fix_test (fun (_ : V) y q a =>
    F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a) 0 y

theorem miss_bound : F.MissBound X d s w K := by
  intro f bf df small G H dg dh adv y
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dA : 𝚺ᴬ₀.DefinablePred (Select (F.Encoded f (p^32)) G H) := inferInstance
  have dB : 𝚺ᴬ₀.DefinablePred (Select (F.Encoded f (p^32)) H G) := inferInstance
  have l := brief_of_bound S.field_short
  obtain ⟨u,du,shift,cap⟩ := shifted_exists l (p^32) dA dB
  rw [show p^33 = p^32*p from pow_succ _ 32] at adv
  obtain ⟨a,b,ha,hb,adv⟩ := adv
  rw [one_mul] at adv
  have high := global_score l S.point_brief dA dB du shift ha hb adv
  obtain ⟨x,dx,hx⟩ := F.sample_matrix S.alphabet S.point_power y
  have ds := S.score_defined F G H y
  have dr : 𝚺ᴬ₀.DefinableRel (fun q a =>
    F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a) := by definability
  have de := (F.error_formulas (fun q a =>
    F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a)
    (fun q a => F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a)
    w K (curveDegree s+1)).1
  apply F.sample_variance S.alphabet S.point_power S.point_brief S.tail_brief dx hx du cap de
  intro q _ miss
  exact F.deficient S.alphabet S.point_power S.power l small hx dx du shift high miss

end DecoderScale

end FFL.FirstOrder.Arithmetic.BoundedPrimes
