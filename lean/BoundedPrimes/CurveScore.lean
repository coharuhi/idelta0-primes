import BoundedPrimes.ParameterChange
import BoundedPrimes.PolynomialScale
import BoundedPrimes.PolynomialCharacter

/-! Score test (8) as a comparison of two exact counts, with reciprocal
threshold D. G and H represent the positive and negative terms of the predictor. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n a b y q z r c X D i j : V} {d : ℕ}
variable {G H : V → Prop}

namespace WordField

variable (F : WordField p)

def Event (G H : V → Prop) (w m P K n y q a i : V) : Prop :=
  ∃ x < P, ∃ u < p,
    F.OnCurve w m y (testPoint p i) (q%P) (q/P) x ∧
    F.Evaluates w K n a (testPoint p i) u ∧
    ((F.charBit u (i%p) ≠ 1 ∧ G (x+P*(i%p))) ∨ (F.charBit u (i%p) = 1 ∧ H (x+P*(i%p))))

instance event_defined [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (w m P K n y : V) :
    𝚺ᴬ₀.DefinableRel₃ (F.Event G H w m P K n y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Event testPoint
  definability

def Score (G H : V → Prop) (w m P K n D y q a : V) : Prop :=
  ∃ u v, CountOf (testSize p) (F.Event G H w m P K n y q a) u ∧
    CountOf (testSize p) (F.Event H G w m P K n y q a) v ∧ D*v + testSize p ≤ D*u

lemma event_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (hc : c < p) (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z) (hi : i < testSize p) (map : F.Change c i j)
    (G H : V → Prop) (y : V) :
    F.Event G H w m P K n y z b i ↔ F.Event G H w m P K n y q a j := by
  have ht := test_point_lt F.closed.size hi
  unfold Event
  simp only [map.1, map.2, F.rescale_on_curve hp ht hc scale, F.substitute_evaluation hp hK hc ht h sub]

theorem event_count_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z)
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (y u : V) :
    CountOf (testSize p) (F.Event G H w m P K n y z b) u ↔
      CountOf (testSize p) (F.Event G H w m P K n y q a) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : 𝚺ᴬ₀.DefinablePred (fun i => F.Event G H w m P K n y z b i) := by definability
  obtain ⟨v, hv, _⟩ := count_exists (P := fun i => F.Event G H w m P K n y z b i) room short
  have eq := (F.change_permutation hc nc).transfer (T := F.Event G H w m P K n y q a)
    room short de hv (fun _ hi _ _ e => F.event_change hp hK hc h sub scale hi e G H y)
  exact ⟨fun hu => (CountOf.unique hv hu) ▸ eq, fun hu => (CountOf.unique eq hu) ▸ hv⟩

theorem score_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z)
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (y D : V) :
    F.Score G H w m P K n D y z b ↔ F.Score G H w m P K n D y q a := by
  unfold Score
  simp only [F.event_count_change hp hK room short hc nc h sub scale G H y,
    F.event_count_change hp hK room short hc nc h sub scale H G y]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
