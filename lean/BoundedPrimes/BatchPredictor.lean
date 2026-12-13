import BoundedPrimes.FirstPredictor

/-! One predictor pair serves all rows of a bounded family of tests.
Its low component is the predictor code and its high component is the row. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s R : V → V → V} {A : V → V → Prop} {P : V → Prop}
variable {n w N M e E C L i W k : V}

def BatchL (s R : V → V → V) (A : V → V → Prop) (n w N M e E C b u : V) : Prop :=
  PredictL s R (A (b/C)) n w N M e E (b%C) u

def BatchR (s R : V → V → V) (A : V → V → Prop) (n w N M e E C b u : V) : Prop :=
  PredictR s R (A (b/C)) n w N M e E (b%C) u

theorem row_hard (hi : i < L)
    (hard : ¬ Predictable (BatchL s R A n w N M e E C) (BatchR s R A n w N M e E C)
      P (C*L) M W k) :
    ¬ Predictable (PredictL s R (A i) n w N M e E) (PredictR s R (A i) n w N M e E)
      P C M W k := by
  rintro ⟨p, hp, adv⟩
  apply hard
  refine ⟨_, join_lt hp hi, ?_⟩
  have l : BatchL s R A n w N M e E C (i*C+p) = PredictL s R (A i) n w N M e E p := by
    funext u
    rw [BatchL, div_mul_add _ _ hp, mod_mul_add_of_lt _ _ hp]
  have r : BatchR s R A n w N M e E C (i*C+p) = PredictR s R (A i) n w N M e E p := by
    funext u
    rw [BatchR, div_mul_add _ _ hp, mod_mul_add_of_lt _ _ hp]
  rwa [l, r]

variable [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s] [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
variable [𝚺ᴬ₀.DefinableRel A]

def RowEval (s R : V → V → V) (A : V → V → Prop) (n w N M e E i p y u : V) : Prop :=
  EvalTable s R (A i) n w N M e E p y u

instance row_eval_defined (n w N M e E : V) :
    𝚺ᴬ₀.DefinableRel₄ (RowEval s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴬ₀.DefinableRel₄ (fun i p y u => ∃ v < N, A i v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < p%n ∧ PackedLookup s R n w M e E p u l) ∨ (¬l < p%n ∧ digit l y = 1)))
  definability

instance batchL_defined (n w N M e E C : V) :
    𝚺ᴬ₀.DefinableRel (BatchL s R A n w N M e E C) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴬ₀.DefinableRel (fun b u =>
    RowEval s R A n w N M e E (b/C) (b%C/N/N) (b%C/N%N) u)
  definability

instance batchR_defined (n w N M e E C : V) :
    𝚺ᴬ₀.DefinableRel (BatchR s R A n w N M e E C) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴬ₀.DefinableRel (fun b u =>
    RowEval s R A n w N M e E (b/C) (b%C/N/N) (b%C%N) u)
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
