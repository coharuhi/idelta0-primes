import BoundedPrimes.Seed

/-!
For any ordered list of distinct positions, interleave the mask bits at
those positions. XOR with a fixed word maps the short mask interval
bijectively onto the subcube with the outside bits fixed.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {t B w N x y a : V} {s : V → V}

structure Positions (s : V → V) (w t : V) : Prop where
  inside : ∀ k < w, s k < t
  inj : ∀ k < w, ∀ j < w, s k = s j → k = j

def Outside (s : V → V) (w t x y : V) : Prop :=
  ∀ i < t, (¬ ∃ k < w, s k = i) → digit i x = digit i y

def MaskBits (s : V → V) (w t B a u : V) : Prop :=
  u < B ∧ ∀ i < t, (digit i u = 1 ↔ ∃ k < w, s k = i ∧ digit k a = 1)

lemma bit_flip (i x y u : V) :
    (digit i y = 1 ↔ digit i x ≠ digit i u) ↔
    (digit i u = 1 ↔ digit i x ≠ digit i y) := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with h | h <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with l | l <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i u) with r | r <;>
    simp [h, l, r]

lemma word_ext (ht : Exponential t B) (hx : x < B) (hy : y < B)
    (same : ∀ i < t, digit i x = 1 ↔ digit i y = 1) : x = y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun i => digit i y = 1) := by definability
  exact (bit_comprehension (P := fun i => digit i y = 1) ht).unique
    ⟨hx, same⟩ ⟨hy, fun _ _ => Iff.rfl⟩

lemma xor_difference (ht : Exponential t B) (hx : x < B) (hy : y < B) (u : V) :
    xorWord t B x u = y ↔ ∀ i < t, (digit i u = 1 ↔ digit i x ≠ digit i y) := by
  obtain ⟨lt, bits⟩ := xor_bits ht hx u
  constructor
  · intro h i hi
    rw [← h]
    exact (bit_flip _ _ _ _).mp (bits i hi)
  · intro h
    exact word_ext ht lt hy fun i hi =>
      (bits i hi).trans ((bit_flip _ _ _ _).mpr (h i hi)).symm

variable [Bounded₁ s] [𝚺ᴬ₀.DefinableFunction₁ s]

lemma mask_exists (ht : Exponential t B) (w : V) (s : V → V)
    [Bounded₁ s] [𝚺ᴬ₀.DefinableFunction₁ s] (a : V) : ∃! u, MaskBits s w t B a u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => ∃ k < w, s k = i ∧ digit k a = 1
  have d : 𝚺ᴬ₀.DefinablePred P := by unfold P; definability
  exact bit_comprehension (P := P) ht

noncomputable def interleave (ht : Exponential t B) (w : V) (s : V → V)
    [Bounded₁ s] [𝚺ᴬ₀.DefinableFunction₁ s] (a : V) := Classical.choose! (mask_exists ht w s a)

lemma mask_graph (ht : Exponential t B) (u : V) :
    u = interleave ht w s a ↔ MaskBits s w t B a u := Classical.choose!_eq_iff_right _

lemma interleave_spec (ht : Exponential t B) (w a : V) :
    MaskBits s w t B a (interleave ht w s a) := (mask_graph ht _).mp rfl

instance interleave_bounded (ht : Exponential t B) (w : V) : Bounded₁ (interleave ht w s) :=
  ⟨&B, fun v => by simpa using (interleave_spec (s := s) ht w (v 0)).1.le⟩

instance interleave_defined (ht : Exponential t B) (w : V) :
    𝚺ᴬ₀.DefinableFunction₁ (interleave ht w s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun u a => MaskBits s w t B a u) := by
    unfold MaskBits
    definability
  exact d.of_iff (fun _ => mask_graph ht _)

/-- The mask bit in position k is forced by the prescribed word y. -/
theorem interleave_iff (ht : Exponential t B) (hs : Positions s w t)
    (hx : x < B) (hy : y < B) :
    xorWord t B x (interleave ht w s a) = y ↔
      Outside s w t x y ∧
      ∀ k < w, (digit k a = 1 ↔ digit (s k) x ≠ digit (s k) y) := by
  rw [xor_difference ht hx hy]
  have mask := (interleave_spec (s := s) ht w a).2
  constructor
  · intro h
    constructor
    · intro i hi off
      by_contra ne
      obtain ⟨k, hk, e, _⟩ := (mask i hi).mp ((h i hi).mpr ne)
      exact off ⟨k, hk, e⟩
    · intro k hk
      have l := hs.inside k hk
      rw [← h (s k) l, mask (s k) l]
      refine ⟨fun hit => ⟨k, hk, rfl, hit⟩, ?_⟩
      rintro ⟨j, hj, eq, hit⟩
      rwa [hs.inj j hj k hk eq] at hit
  · rintro ⟨off, sel⟩ i hi
    rw [mask i hi]
    constructor
    · rintro ⟨k, hk, rfl, hit⟩
      exact (sel k hk).mp hit
    · intro ne
      obtain ⟨k, hk, rfl⟩ := Classical.byContradiction (fun h => ne (off i hi h))
      exact ⟨k, hk, rfl, (sel k hk).mpr ne⟩

/-- All outside positions are preserved, and every compatible target
has exactly one preimage in the mask interval. Only the two indicated
powers have been assumed to exist. -/
theorem subcube_bijection (ht : Exponential t B) (hw : Exponential w N)
    (hs : Positions s w t) (hx : x < B) :
    (∀ a < N, xorWord t B x (interleave ht w s a) < B ∧
      Outside s w t x (xorWord t B x (interleave ht w s a))) ∧
    ∀ y < B, Outside s w t x y →
      ∃! a, a < N ∧ xorWord t B x (interleave ht w s a) = y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · intro a _
    have hy := (xor_bits ht hx (interleave ht w s a)).1
    exact ⟨hy, ((interleave_iff (a := a) ht hs hx hy).mp rfl).1⟩
  intro y hy ho
  let P := fun k => digit (s k) x ≠ digit (s k) y
  have d : 𝚺ᴬ₀.DefinablePred P := by unfold P; definability
  obtain ⟨a, ⟨ha, hit⟩, un⟩ := bit_comprehension (P := P) hw
  refine ⟨a, ⟨ha, (interleave_iff ht hs hx hy).mpr ⟨ho, hit⟩⟩, ?_⟩
  rintro b ⟨hb, eq⟩
  exact un b ⟨hb, ((interleave_iff ht hs hx hy).mp eq).2⟩

/-- Equation (2) with the concrete masks for an arbitrary ordered set of
positions. See subcube_bijection for the range and multiplicities of the sum. -/
theorem subcube_discrepancy {a c : ℕ} {X D e d : V} {p q r : V → V}
    [Bounded₁ p] [𝚺ᴬ₀.DefinableFunction₁ p] [Bounded₁ q] [𝚺ᴬ₀.DefinableFunction₁ q]
    [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    (ht : Exponential t B) (hw : Exponential w N) (hs : Positions s w t)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : N ≤ (log X)^a) (room : 2*D < X^(c+1))
    (bounds : ∀ z, 0 < z → z < 2*B → p z ≤ D ∧ q z ≤ D ∧ r z ≤ D)
    (hp : AverageTree B e p) (hq : AverageTree B e q) (hr : AverageTree B e r)
    (gap : Apart (2*(d + t*(2*e))) (2*p 1) (q 1 + r 1)) :
    ((∀ x < B, ∀ y < B, Outside s w t x y →
        ∃! j, j < N ∧ xorWord t B x (interleave ht w s j) = y)) ∧
    (LeafGap t B N (2*d) (interleave ht w s) (fun z => 2*p z) (fun z => q z + r z) ∨
     LeafGap t B N (2*d) (interleave ht w s) (fun z => q z + r z) (fun z => 2*p z)) :=
  ⟨fun _ hx => (subcube_bijection ht hw hs hx).2,
    xor_discrepancy (interleave ht w s) ht pos big len hw.range_pos room bounds hp hq hr gap⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
