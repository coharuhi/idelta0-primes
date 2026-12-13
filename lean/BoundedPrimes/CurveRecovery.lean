import BoundedPrimes.CurveFailure
import BoundedPrimes.Pointwise

/-! Feed the constructed candidate test to the actual per-location interface
from §6. The open analytic input is the rate for the specified failure event. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j b : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def Interpolates (loc f : V → V) (Y : V → V → Prop) (w m P K n b : V) : Prop :=
  (∀ x < P, f x < p) ∧ (∀ i < (b+1)*b, loc i < P) ∧
  (∀ i ≤ b, ∀ l < b, ∀ y, Y y i → (f (loc (i*b+l)) = 1 ↔ digit l y = 1)) ∧
  ∀ i < (b+1)*b, ∀ q < P*P, ∃ a < K, F.Restriction f w m P K n (loc i) q a

def FailureRate (loc f : V → V) (G H : V → V → Prop) (X w m P K n D b j : V) : Prop :=
  ∀ i < (b+1)*b, ∃ v, CountOf (P*P) (F.Failure f G H w m P K n D j (loc i)) v ∧
    (log X)^12*v ≤ P*P

lemma locate_test (T : V → V → V → V → Prop) (loc : V → V)
    [𝚺ᴬ₀.DefinableRel₄ T] [Bounded₁ loc] [𝚺ᴬ₀.DefinableFunction₁ loc] :
    𝚺ᴬ₀.DefinableRel₄ (fun j h i a => T j h (loc i) a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

lemma locate_failure (T : V → V → V → Prop) (loc : V → V) (j : V)
    [𝚺ᴬ₀.DefinableRel₃ T] [Bounded₁ loc] [𝚺ᴬ₀.DefinableFunction₁ loc] :
    𝚺ᴬ₀.DefinableRel (fun i z => T j (loc i) z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem curve_recovery {loc f : V → V} {Y G H : V → V → Prop}
    [Bounded₁ loc] [𝚺ᴬ₀.DefinableFunction₁ loc] [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] (hp : Exponential w p)
    (hP : Exponential (w*m) P) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (sample : P*P ≤ (log X)^d) (key : P*P*p ≤ X) (small : K ≤ X)
    (interp : F.Interpolates loc f Y w m P K n b)
    (rate : F.FailureRate loc f G H X w m P K n D b j) :
    Pointwise (fun l h i a => F.Candidate G H w m P K n D l h (loc i) a)
      (F.OutputOne w K n) Y X b j d := by
  obtain ⟨rangeF, rangeL, bits, restrict⟩ := interp
  have pos := mul_pos hP.range_pos hP.range_pos
  have := F.failure_formula room short f G H w m P K n D
  refine ⟨P*P, pos, sample, fun z => z+P*P*f (z%P),
    fun i z => F.Failure f G H w m P K n D j (loc i) z, ?_,
    locate_failure _ loc j, rate, ?_⟩
  · intro z hz
    exact (pack_lt hz (rangeF _ (mod_lt z hP.range_pos))).trans_le key
  · intro z hz i hi l hl good
    have li : i*b+l < (b+1)*b := by
      rw [add_mul, one_mul]
      exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right hi) hl
    let y := loc (i*b+l)
    obtain ⟨q, ⟨hq, anchor⟩, _⟩ :=
      (F.anchor_permutation hp hP F.closed.size one_ne_zero y).backward z hz
    obtain ⟨a, ha, e⟩ := restrict _ li q hq
    have ok := not_or.mp (fun h => good ⟨q,hq,anchor,a,ha,e,h⟩)
    obtain ⟨x, hx, point, value⟩ := e 1 F.closed.size
    have same := (F.curve_value hp hP F.closed.size y (q%P) (q/P)).unique ⟨hx,point⟩
      ⟨mod_lt z hP.range_pos,anchor.1⟩
    rw [same] at value
    have iff := F.candidate_correct (G := G) (H := H) (j := j) (D := D)
      hp hP hq hz anchor (rangeF _ (mod_lt z hP.range_pos))
      ha value (of_not_not ok.1) ok.2
    exact ⟨a, ha.trans_le small, (iff a).mpr rfl, fun u _ => (iff u).mp,
      fun v hv => (F.restriction_at_zero hp hP hK (rangeL _ li) (rangeF _ (rangeL _ li)) e).trans
        (bits i hi l hl v hv)⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
