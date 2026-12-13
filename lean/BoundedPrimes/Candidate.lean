import BoundedPrimes.ScoreFormula
import BoundedPrimes.CompetitorChange

/-! A fixed per-bit decoder test. The key packs z and B together, then the
anchor value. The predicate contains no message and no access to the encoder. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def CheckAnchor (w m P K n : V) (S : V → V → V → V → Prop)
    (j h y a : V) : Prop :=
  a < K ∧ h < P*P*p ∧ F.Evaluates w K n a 1 (h/(P*P)) ∧
    ∃ q < P*P, F.Anchor w m P y 1 q (h%(P*P)) ∧ S j y q a

theorem check_anchor_formula (w m P K n : V) (S : V → V → V → V → Prop)
    [𝚺ᴬ₀.DefinableRel₄ S] :
    𝚺ᴬ₀.DefinableRel₄ (F.CheckAnchor w m P K n S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CheckAnchor Anchor OnCurve curve
  definability

def Candidate (G H : V → V → Prop) (w m P K n D : V) (j h y a : V) : Prop :=
  F.CheckAnchor w m P K n (fun l => F.Score (G l) (H l) w m P K n D) j h y a

def OutputOne (w K n a : V) : Prop := F.Evaluates w K n a 0 1

instance output_one_defined (w K n : V) : 𝚺ᴬ₀.DefinablePred (F.OutputOne w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OutputOne
  definability

theorem candidate_formula (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (G H : V → V → Prop) [𝚺ᴬ₀.DefinableRel G] [𝚺ᴬ₀.DefinableRel H] (w m P K n D : V) :
    𝚺ᴬ₀.DefinableRel₄ (F.Candidate G H w m P K n D) := by
  have s := F.score_formula room short G H w m P K n D
  exact F.check_anchor_formula w m P K n (fun j y q a => F.Score (G j) (H j) w m P K n D y q a)

variable {j y q z u a : V} {G H : V → V → Prop}

theorem candidate_correct (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hq : q < P*P) (hz : z < P*P) (anchor : F.Anchor w m P y 1 q z)
    (hu : u < p) (ha : a < K) (value : F.Evaluates w K n a 1 u)
    (pass : F.Score (G j) (H j) w m P K n D y q a)
    (good : ¬ F.Competitor (G j) (H j) w m P K n D y q a 1) :
    ∀ b, F.Candidate G H w m P K n D j (z+P*P*u) y b ↔ b = a := by
  intro b
  have pos := mul_pos hP.range_pos hP.range_pos
  have low : (z+P*P*u)%(P*P) = z := by
    rw [add_comm, mul_comm (P*P), mod_mul_add_of_lt _ _ hz]
  have high : (z+P*P*u)/(P*P) = u := by
    rw [div_add_mul_self' _ _ pos, div_eq_zero_of_lt _ hz, zero_add]
  unfold Candidate CheckAnchor
  rw [low, high]
  constructor
  · rintro ⟨hb, _, eb, q', hq', anchor', pass'⟩
    have same := ((F.anchor_permutation hp hP F.closed.size one_ne_zero y).backward z hz).unique
      ⟨hq',anchor'⟩ ⟨hq,anchor⟩
    subst q'
    exact of_not_not fun ne => good ⟨b,hb,ne,pass',u,hu,value,eb⟩
  · rintro rfl
    exact ⟨ha, pack_lt hz hu, value, q, hq, anchor, pass⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
