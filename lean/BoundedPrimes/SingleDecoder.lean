import BoundedPrimes.Predictor
import BoundedPrimes.MessageSchema

/-! The decoder in §6.2. Test p h i q is the candidate check at location i
for predictor p and anchor h. One q below U must pass. One q records the
value at zero. No message is an argument of the decoder. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {Test : V → V → V → V → Prop} {One : V → Prop}
variable {B b C K U d p h i l : V}

def ReadOne (Test : V → V → V → V → Prop) (One : V → Prop) (U p h i : V) : Prop :=
  ∃ q < U, Test p h i q ∧ (∀ r < U, Test p h i r → r = q) ∧ One q

def ReadCode (Test : V → V → V → V → Prop) (One : V → Prop) (C K U d i : V) : Prop :=
  d < C*K ∧ ReadOne Test One U (d%C) (d/C) i

def SingleDecoder (Test : V → V → V → V → Prop) (One : V → Prop)
    (B b C K U y d i : V) : Prop :=
  y < B ∧ ∀ l < b, digit l y = 1 ↔ ReadCode Test One C K U d (i*b+l)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma read_one_iff {q : V} (hq : q < U) (hit : Test p h i q)
    (uniq : ∀ r < U, Test p h i r → r = q) (One : V → Prop) :
    ReadOne Test One U p h i ↔ One q := by
  constructor
  · rintro ⟨r, hr, h', _, bit⟩
    rwa [uniq _ hr h'] at bit
  · exact fun bit => ⟨q, hq, hit, uniq, bit⟩

lemma read_code_iff (hp : p < C) (hh : h < K)
    (Test : V → V → V → V → Prop) (One : V → Prop) (U i : V) :
    ReadCode Test One C K U (h*C+p) i ↔ ReadOne Test One U p h i := by
  simp only [ReadCode, join_lt hp hh, mod_mul_add_of_lt _ _ hp, div_mul_add _ _ hp, true_and]

variable [𝚺ᴬ₀.DefinableRel₄ Test] [𝚺ᴬ₀.DefinablePred One]

instance read_one_defined (U : V) : 𝚺ᴬ₀.DefinableRel₃ (ReadOne Test One U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadOne
  definability

instance read_code_defined (C K U : V) : 𝚺ᴬ₀.DefinableRel (ReadCode Test One C K U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadCode
  definability

instance single_decoder_defined (B b C K U : V) :
    𝚺ᴬ₀.DefinableRel₃ (SingleDecoder Test One B b C K U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SingleDecoder
  definability

theorem single_decoder_total (hb : Exponential b B) (C K U d i : V) :
    ∃! y, SingleDecoder Test One B b C K U y d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun l => ReadCode Test One C K U d (i*b+l)
  have f : 𝚺ᴬ₀.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hb

theorem single_decoder_graph (hb : Exponential b B) (C K U : V) :
    DecoderGraph (SingleDecoder Test One B b C K U) B b := by
  intro d _ i _
  obtain ⟨y, hy, un⟩ := single_decoder_total (Test := Test) (One := One) hb C K U d i
  exact ⟨y, hy.1, hy, fun z _ => un z⟩

instance edit_gap_defined {F : V → V → V → Prop} [𝚺ᴬ₀.DefinableRel₃ F] (B b : V) :
    𝚺ᴬ₀.DefinableRel₃ (Gap F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Gap
  definability

instance edit_first_defined {F : V → V → V → Prop} [𝚺ᴬ₀.DefinableRel₃ F] (B b : V) :
    𝚺ᴬ₀.DefinableRel₃ (FirstGap F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FirstGap
  definability

instance edited_defined {F : V → V → V → Prop} [𝚺ᴬ₀.DefinableRel₃ F] (B b : V) :
    𝚺ᴬ₀.DefinableRel (Message F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Message
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
