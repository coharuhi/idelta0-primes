import BoundedPrimes.Advantage
import BoundedPrimes.Lookup

/-! Reduction from a gap on a slice to a predictor using only the supplied bits.
This part is shared by exact and approximate seed trees. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s R : V → V → V} {P A : V → Prop} {f : V → V}
variable {X n w t e S N M E D j x y y₀ y₁ W k : V} {a : ℕ}

def BadSlice (s : V → V → V) (P A : V → Prop) (n w t N M S W k j y y₀ y₁ : V) : Prop :=
  ∃ x < S, ∃ f : V → V, Slice s w t S M j x f ∧
    SampleGap (fun i => SeedTest s P A n w N M (j+1) y (f i))
      (fun i => SeedTest s P A n w N M j y₀ (f i))
      (fun i => SeedTest s P A n w N M j y₁ (f i)) M W k

theorem WitnessFixing.sample (h : WitnessFixing s P A n w t N M S W j y y₀ y₁) :
    BadSlice s P A n w t N M S W 2 j y y₀ y₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨m, _, _, _, un, gap⟩ := h
  have slice (x : V) (hx : x < S) :
      Slice s w t S M j x (fun i => xorWord t S x (m i)) := by
    have d : DefinableBoundedFunction₁ (fun i => xorWord t S x (m i)) := by
      unfold xorWord
      definability
    exact ⟨d.1, d.2, (un _ hx).1, (un _ hx).2⟩
  rcases gap with ⟨x, hx, u, v, hu, hv, lt⟩ | ⟨x, hx, v, u, hv, hu, lt⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inl lt⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inr lt⟩

instance supplied_defined [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R] [𝚺ᴬ₀.DefinablePred A]
    (n w N M e E j c y : V) :
    𝚺ᴬ₀.DefinablePred (Supplied s R A n w N M e E j c y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Supplied
  definability

theorem BadSlice.tables [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (bad : BadSlice s P A n w t N M S W k j y y₀ y₁)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (d : Design n w t e s) (hj : j < n) (ht : Exponential t S)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (rank : ∀ m < M, MaskRank w m (R m))
    (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    ∃ c < D, let G := Supplied s R A n w N M e E j c
             Advantage P (G y₀) (G y₁) M W k ∨ Advantage P (G y₁) (G y₀) M W k := by
  have := d.bounded
  have := d.formula
  obtain ⟨x, _, f, slice, gap⟩ := bad
  obtain ⟨c, hc, rep⟩ := pack_overlap_tables (P := P) d hj hm he hd rank x S
  refine ⟨c, hc, slice.advantage (d.positions j hj) ht hm room short gap ?_⟩
  intro i hi u res
  obtain ⟨hr, off⟩ := slice.into i hi
  have a₀ := rep.test hr off res A n N y₀
  have a₁ := rep.test hr off res A n N y₁
  refine ⟨a₀, a₁, ?_⟩
  obtain ⟨z, o⟩ := seed_test_split (s := s) (P := P) (A := A) (M := M)
    (w := w) (r := f i) (N := N) h₀ h₁
  rw [output_bit hm res] at z o
  by_cases hit : P u
  · simpa only [Select, hit, not_true_eq_false, false_and, false_or, true_and] using
      (o hit).trans a₁.symm
  · simpa only [Select, hit, not_false_eq_true, true_and, false_and, or_false] using
      (z hit).trans a₀.symm

end FFL.FirstOrder.Arithmetic.BoundedPrimes
