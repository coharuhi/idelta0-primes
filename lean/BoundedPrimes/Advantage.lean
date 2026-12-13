import BoundedPrimes.CubeInputs

/-! Represent the predictor by two tests G and H. Its value is 1_G − 1_H.
Comparison of the two unsigned counts below expresses correlation with (−1)^P. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {P F G H : V → Prop} {M k W : V}

def Select (P G H : V → Prop) (i : V) : Prop :=
  (¬ P i ∧ G i) ∨ (P i ∧ H i)

instance select_defined [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] :
    𝚺ᴬ₀.DefinablePred (Select P G H) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Select
  definability

def Advantage (P G H : V → Prop) (M W k : V) : Prop :=
  ∃ u v, CountOf M (Select P G H) u ∧ CountOf M (Select P H G) v ∧ W*v + k*M < W*u

def SampleGap (F G H : V → Prop) (M W k : V) : Prop :=
  ∃ u v, Sums M (twiceBit F) u ∧ Sums M (pairBit G H) v ∧ Apart (k*M) (W*u) (W*v)

lemma select_sum (P G H : V → Prop) (i : V) :
    (truthBit (Select P G H i) : V) + truthBit (Select P H G i) = pairBit G H i := by
  by_cases b : P i
  · simp [pairBit, Select, b, add_comm]
  · simp [pairBit, Select, b]

lemma signed_gap {u v : V} (gap : Apart (k*M) (W*(2*u)) (W*(u+v))) :
    W*v + k*M < W*u ∨ W*u + k*M < W*v := by
  unfold Apart at gap
  rw [two_mul, mul_add, mul_add, add_assoc, add_assoc] at gap
  exact gap.imp (add_lt_add_iff_left _ |>.mp) (add_lt_add_iff_left _ |>.mp)

variable {s : V → V → V} {w t S j x : V} {f : V → V}

/-- Transfer the discrepancy in either direction. The test with the true bit
has twice its count in the first sum and occurs once in the second sum. -/
theorem Slice.advantage [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H]
    {a : ℕ} {X : V} {L R : V → Prop}
    (slice : Slice s w t S M j x f) (hs : Positions (s j) w t)
    (ht : Exponential t S) (hm : Exponential w M)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (gap : SampleGap F L R M W k)
    (tests : ∀ i < M, ∀ u, Restricted s w M (f i) j u →
      (G u ↔ L i) ∧ (H u ↔ R i) ∧ (F i ↔ Select P G H u)) :
    Advantage P G H M W k ∨ Advantage P H G M W k := by
  let B := fun i => OutputBit s P w M (f i) j
  have other (i : V) (hi : i < M) (u : V) (h : Restricted s w M (f i) j u) :
      Select P H G u ↔ Select B R L i := by
    obtain ⟨l, r, _⟩ := tests i hi u h
    simp only [Select, B, l, r, output_bit hm h]
  obtain ⟨u, cu, fu⟩ := slice.count hs ht hm room short (Select P G H) F
    (fun i hi y h => (tests i hi y h).2.2.symm)
  obtain ⟨v, cv, fv⟩ := slice.count hs ht hm room short (Select P H G) _ other
  obtain ⟨p, q, fp, gq, diff⟩ := gap
  have eq : p = 2*u := fp.unique (Sums.scale fu 2)
  have eq' : q = u+v := by
    apply gq.unique
    apply (Sums.add fu fv).congr
    intro i hi
    obtain ⟨y, h, _⟩ := restricted_unique s hm (f i) j
    obtain ⟨l, r, b⟩ := tests i hi y h
    rw [b, ← other i hi y h, select_sum, pairBit, pairBit, l, r]
  rw [eq, eq'] at diff
  rcases signed_gap diff with pos | neg
  · exact Or.inl ⟨u, v, cu, cv, pos⟩
  · exact Or.inr ⟨v, u, cv, cu, neg⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
