import BoundedPrimes.TestSign

/-! The character inner-product bound on the decoder's actual packed interval, including repeated columns. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S


lemma test_brief : Brief (testSize p) := brief_of_bound S.test_short

theorem packed_correlation (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    2*tally (testSize p) (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) ≤
        testSize p+p*curveDegree s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have l := brief_of_bound S.field_short
  have r := S.tail_brief
  have d : 𝚺ᴬ₀.DefinablePred (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) := by definability
  have de : 𝚺ᴬ₀.DefinableRel (fun t v =>
      F.SameChar w K (curveDegree s+1) a b (1+t) v) := by definability
  have db := bit_matrix (fun t v => F.SameChar w K (curveDegree s+1) a b (1+t) v)
  obtain ⟨u,su,lim⟩ := S.correlation F ha hb ne
  have eq := (r.spatial_sum l db).unique su
  unfold tally testSize
  rw [l.unpack r (bit_defined (fun i =>
    F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i)) db
      (fun v hv t ht => ?_),eq,mul_comm p (p-1)]
  · exact lim
  · have hi : v+p*t < testSize p := pack_lt hv ht
    rw [F.same_sign S.alphabet S.power hi, testPoint,high_pack hv,low_pack hv,add_comm t]

theorem repeated_correlation (ha : a < K) (hb : b < K) (E : Prop) (rep : a=b → E) :
    2*tally (testSize p) (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) ≤
        testSize p+p*curveDegree s + testSize p*truthBit E := by
  by_cases ne : a=b
  · have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have d : 𝚺ᴬ₀.DefinablePred (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) := by definability
    have cap := count_bit_bound (S.test_brief.choose_count (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i))
    rw [two_mul,show (truthBit E : V) = 1 by simp [truthBit,rep ne],mul_one]
    exact add_le_add (cap.trans le_self_add) cap
  · exact (S.packed_correlation F ha hb ne).trans le_self_add

end DecoderScale

end FFL.FirstOrder.Arithmetic.BoundedPrimes
