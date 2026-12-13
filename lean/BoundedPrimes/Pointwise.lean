import BoundedPrimes.MessageSizes

/-! Per-location form of the remaining §5 input. The code need only succeed
at each individual location with failure rate at most H⁻¹². It need not
provide a simultaneously correct description or its storage estimate. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {X N M W k b B : V} {C q : ℕ}

/-- A test for a unique candidate q and its bit at zero must work with a
key below X. R counts the possible random choices. The field construction
is still needed to supply this hypothesis. -/
def Pointwise (Test : V → V → V → V → Prop) (One : V → Prop)
    (Y : V → V → Prop) (X b p : V) (a : ℕ) : Prop :=
  ∃ R, 0 < R ∧ R ≤ (log X)^a ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < X) ∧ 𝚺ᴬ₀.DefinableRel bad ∧
      (∀ i < (b+1)*b, ∃ v, CountOf R (bad i) v ∧ (log X)^12*v ≤ R) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i*b+l) j →
        ∃ q < X, Test p (key j) (i*b+l) q ∧
          (∀ r < X, Test p (key j) (i*b+l) r → r = q) ∧
          ∀ y, Y y i → (One q ↔ digit l y = 1)

/-- The polynomial coefficient vectors and anchor data fit below X.
The candidate check is fixed before the message, with no advice from it. -/
def PointCode (X M W : V) (C q : ℕ) : Prop :=
  ∀ (G H : V → V → Prop), 𝚺ᴬ₀.DefinableRel G → 𝚺ᴬ₀.DefinableRel H →
    ∃ (a : ℕ) (Test : V → V → V → V → Prop) (One : V → Prop),
      12 ≤ a ∧ CountRoom X a ∧ 𝚺ᴬ₀.DefinableRel₄ Test ∧ 𝚺ᴬ₀.DefinablePred One ∧
      ∀ B, Exponential (messageLength X C) B →
        ∀ Y : V → V → Prop, 𝚺ᴬ₀.DefinableRel Y → WordTable Y B (messageLength X C) →
          ∃ P : V → Prop, 𝚺ᴬ₀.DefinablePred P ∧ ∀ p < X^q,
            Advantage P (G p) (H p) M W 1 → Pointwise Test One Y X (messageLength X C) p a

lemma Advantage.lower {P G H : V → Prop} (h : Advantage P G H M W k) (hk : 1 ≤ k) :
    Advantage P G H M W 1 := by
  obtain ⟨u, v, cu, cv, lt⟩ := h
  exact ⟨u, v, cu, cv, lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_right hk) _) lt⟩

theorem PointCode.coding (localCode : PointCode X M W C q)
    (base : 2 ≤ log X) (big : (messageFactor C : V) ≤ log X)
    (fit : 2*(q+1) ≤ messageFactor C) (hk : 1 ≤ k) :
    CodingFor X (X^q) M W k := by
  intro L le G H dG dH
  obtain ⟨a, Test, One, deg, room, test, one, encode⟩ := localCode G H dG dH
  obtain ⟨B, hb⟩ := message_power C room.pos
  obtain ⟨pos, size⟩ := message_locations C base big
  have short := size.le.trans (pow_le_pow_right₀ (one_lt_two.le.trans base) deg)
  have space := (Arithmetic.mul_le_mul_right le).trans (message_space C base fit hb)
  refine ⟨a, room, _, B, X, X, pos, hb, short, space, Test, One, test, one, ?_⟩
  intro Y dy valid
  obtain ⟨P, dp, localBound⟩ := encode B hb Y dy valid
  refine ⟨P, dp, ?_⟩
  intro p hp adv
  obtain ⟨R, pr, small, key, bad, bound, db, rate, ok⟩ :=
    localBound p (lt_of_lt_of_le hp le) (adv.lower hk)
  refine ⟨R, R/((log X)^12), small, rate_to_total pr size, key, bad, bound, db, ?_, ok⟩
  intro i hi
  obtain ⟨v, count, good⟩ := rate i hi
  exact ⟨v, rate_to_count (lt_of_lt_of_le zero_lt_two base) good, count⟩

def HasPointCode (X : V) (C K d q : ℕ) : Prop :=
  ∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ PointCode X M ((log X)^d) C q

/-- Both passes of §6 under the stated local input at precisions d+10 and d.
No design, seed oracle, compression, global decoder, or tree is a hypothesis. -/
theorem section_six_from_pointwise {n : V} (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : n ≤ (C : V)*log X)
    (first : HasPointCode X C K (d+10) (4+C*2))
    (second : HasPointCode X C K d (C*19)) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, 𝚺ᴬ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have base := (first_threshold K (six_sizes C K d large).1).1
  obtain ⟨v, U, lv, uv, hv, code₁⟩ := first
  obtain ⟨w, M, lw, uw, hm, code₂⟩ := second
  exact section_six C K d hc large length
    ⟨⟨v, U, lv, uv, hv, code₁.coding base big (by unfold messageFactor; omega) one_lt_two.le⟩,
      w, M, lw, uw, hm, code₂.coding base big (by unfold messageFactor; omega) le_rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
