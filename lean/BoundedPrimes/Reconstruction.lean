import BoundedPrimes.SingleDecoder

/-! From local bounds at a single location to one description valid at all locations.
The hypothesis on local failures isolates the part of §5 still to be constructed. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {Test : V → V → V → V → Prop} {One : V → Prop} {Y : V → V → Prop}
variable {X B b C K U p : V} {a : ℕ}

def WordTable (Y : V → V → Prop) (B b : V) : Prop :=
  ∀ i ≤ b, ∃ y < B, Y y i ∧ ∀ z, Y z i → z = y

/-- R is the sample space for the random pair of vectors. Key adds the
correct anchor value. The candidate search and One have already been fixed.
The per-location bound d suffices, even for dependent failures. -/
def LocalRecovery (Test : V → V → V → V → Prop) (One : V → Prop)
    (Y : V → V → Prop) (X b K U p : V) (a : ℕ) : Prop :=
  ∃ R d, R ≤ (log X)^a ∧ (b+1)*b*d < R ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < K) ∧ 𝚺ᴬ₀.DefinableRel bad ∧
      (∀ i < (b+1)*b, ∃ v ≤ d, CountOf R (bad i) v) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i*b+l) j →
        ∃ q < U, Test p (key j) (i*b+l) q ∧
          (∀ r < U, Test p (key j) (i*b+l) r → r = q) ∧
          ∀ y, Y y i → (One q ↔ digit l y = 1)

/-- The correct key is used only to exhibit a code. The decoder never
has to determine whether the supplied key is correct. -/
theorem LocalRecovery.shared (loc : LocalRecovery Test One Y X b K U p a)
    (room : CountRoom X a) (short : (b+1)*b ≤ (log X)^a) :
    ∃ h < K, ∀ i ≤ b, ∀ y, Y y i → ∀ l < b,
      (digit l y = 1 ↔ ReadOne Test One U p h (i*b+l)) := by
  obtain ⟨R, d, small, low, key, bad, bound, _, errors, ok⟩ := loc
  obtain ⟨j, hj, good⟩ := avoid_cover room short small errors low
  refine ⟨key j, bound j hj, ?_⟩
  intro i hi y hy l hl
  have lt : i*b+l < (b+1)*b := by
    rw [mul_comm (b+1)]
    exact join_lt hl (le_iff_lt_succ.mp hi)
  obtain ⟨q, hq, hit, un, same⟩ := ok j hj i hi l hl (good _ lt)
  exact ((read_one_iff hq hit un One).trans (same y hy)).symm

theorem LocalRecovery.reconstruct (loc : LocalRecovery Test One Y X b K U p a)
    (room : CountRoom X a) (short : (b+1)*b ≤ (log X)^a)
    (space : C*K ≤ B) (hp : p < C) :
    ∃ d < B, ∀ i ≤ b, ∀ y < B, Y y i → SingleDecoder Test One B b C K U y d i := by
  obtain ⟨h, hh, read⟩ := loc.shared room short
  refine ⟨h*C+p, lt_of_lt_of_le (join_lt hp hh) space, ?_⟩
  intro i hi y hy hit
  exact ⟨hy, fun l hl => (read i hi y hit l hl).trans (read_code_iff hp hh Test One U _).symm⟩

variable {G H : V → V → Prop} {M W k : V}

/-- The missing coding theorem from §5 stated at the level of one location.
Test and One must be selected before any message. The bit source may
depend on the message but is fixed before the predictor description p. -/
def Coding (G H : V → V → Prop) (X C M W k : V) (a : ℕ) : Prop :=
  ∃ b B K U, 0 < b ∧ Exponential b B ∧ (b+1)*b ≤ (log X)^a ∧ C*K ≤ B ∧
    ∃ (Test : V → V → V → V → Prop) (One : V → Prop),
      𝚺ᴬ₀.DefinableRel₄ Test ∧ 𝚺ᴬ₀.DefinablePred One ∧
      ∀ Y : V → V → Prop, 𝚺ᴬ₀.DefinableRel Y → WordTable Y B b →
        ∃ P : V → Prop, 𝚺ᴬ₀.DefinablePred P ∧
          ∀ p < C, Advantage P (G p) (H p) M W k →
            LocalRecovery Test One Y X b K U p a

/-- The order of choices in §6.3. Apply the local coding theorem only to
the first missed edit of the already constructed decoder. -/
theorem Coding.hard (code : Coding G H X C M W k a) (room : CountRoom X a) :
    ∃ P : V → Prop, 𝚺ᴬ₀.DefinablePred P ∧ ¬Predictable G H P C M W k := by
  obtain ⟨b, B, K, U, pos, hb, short, space, Test, One, _, _, encode⟩ := code
  let F := SingleDecoder Test One B b C K U
  have graph : DecoderGraph F B b := single_decoder_graph hb C K U
  obtain ⟨valid, missed⟩ := message_missing pos hb graph
  obtain ⟨P, dp, localBound⟩ := encode (Message F B b) inferInstance valid
  refine ⟨P, dp, ?_⟩
  rintro ⟨p, hp, adv⟩
  exact missed ((localBound _ hp adv).reconstruct room short space hp)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
