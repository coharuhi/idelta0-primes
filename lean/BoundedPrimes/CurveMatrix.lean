import BoundedPrimes.SectionSixBounds
import BoundedPrimes.Variance
import BoundedPrimes.PackSum

/-! A bounded numerical choice of the curve point, and the graph properties of its columns. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


def Samples (w m P y : V) (x : V → V → V) : Prop :=
  ∀ q t, t < p-1 → x q t < P ∧ F.OnCurve w m y (1+t) (q%P) (q/P) (x q t)

theorem sample_matrix (hp : Exponential w p) (hP : Exponential (w*m) P) (y : V) :
    ∃ x, DefinableBoundedFunction₂ x ∧ F.Samples w m P y x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ex (q t : V) := F.curve_value hp hP (mod_lt (1+t) F.pow.pos) y (q%P) (q/P)
  let x := fun q t => Classical.choose! (ex q t)
  have spec (q t z : V) : z = x q t ↔ z < P ∧ F.OnCurve w m y ((1+t)%p) (q%P) (q/P) z :=
    Classical.choose!_eq_iff_right _
  have dx : 𝚺ᴬ₀.DefinableRel₃
      (fun z q t => z < P ∧ F.OnCurve w m y ((1+t)%p) (q%P) (q/P) z) := by
    unfold OnCurve curve
    definability
  refine ⟨x, ⟨⟨&P,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dx.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,?_⟩
  intro q t ht
  have u := (spec q t _).mp rfl
  have e : (1+t)%p = 1+t := by simpa using low_pack (F.nonzero_point ht).1 0
  rwa [e] at u

lemma sample_unique (hp : Exponential w p) (hP : Exponential (w*m) P)
    {x : V → V → V} (hx : F.Samples w m P y x) {t : V} (ht : t < p-1)
    (hz : z < P) (e : F.OnCurve w m y (1+t) (q%P) (q/P) z) : x q t = z :=
  (F.curve_value hp hP (F.nonzero_point ht).1 y (q%P) (q/P)).unique (hx _ _ ht) ⟨hz,e⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
