import BoundedPrimes.FixedSample

/-! The sign is encoded by the order of the two forced suffix words.
The bit tests take a single description and an input. Neither calls the source P. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s R : V → V → V} {P A : V → Prop}
variable {X n w t e S N M E D j y y₀ y₁ W k : V} {a : ℕ}

def predictorSize (n N D : V) := N*(N*(n*D))

def predictorCode (n N j c l r : V) := ((c*n+j)*N+l)*N+r

def EvalTable (s R : V → V → V) (A : V → Prop) (n w N M e E p y u : V) : Prop :=
  Supplied s R A n w N M e E (p%n) (p/n) y u

def PredictL (s R : V → V → V) (A : V → Prop) (n w N M e E b u : V) : Prop :=
  EvalTable s R A n w N M e E (b/N/N) (b/N%N) u

def PredictR (s R : V → V → V) (A : V → Prop) (n w N M e E b u : V) : Prop :=
  EvalTable s R A n w N M e E (b/N/N) (b%N) u

def Predictable (G H : V → V → Prop) (P : V → Prop) (C M W k : V) : Prop :=
  ∃ b < C, Advantage P (G b) (H b) M W k

lemma join_lt {l r B C : V} (hl : l < B) (hr : r < C) : r*B+l < B*C := by
  rw [mul_comm r B, add_comm]
  exact pack_lt hl hr

theorem predictor_code {c : V} (hj : j < n) (hc : c < D)
    (hl : y₀ < N) (hr : y₁ < N) (s R : V → V → V) (A : V → Prop) (w M e E : V) :
    let b := predictorCode n N j c y₀ y₁
    b < predictorSize n N D ∧
    PredictL s R A n w N M e E b = Supplied s R A n w N M e E j c y₀ ∧
    PredictR s R A n w N M e E b = Supplied s R A n w N M e E j c y₁ := by
  refine ⟨join_lt hr (join_lt hl (join_lt hj hc)), ?_⟩
  constructor <;> funext u <;>
    simp only [PredictL, PredictR, EvalTable, predictorCode, div_mul_add _ _ hr,
      mod_mul_add_of_lt _ _ hr, div_mul_add _ _ hl, mod_mul_add_of_lt _ _ hl,
      div_mul_add _ _ hj, mod_mul_add_of_lt _ _ hj]

section Uniform
variable [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s] [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
variable [𝚺ᴬ₀.DefinablePred A]

def PackedLookup (s R : V → V → V) (n w M e E p u l : V) : Prop :=
  Lookup s R w M e E (p%n) (p/n) u l

instance packed_lookup_defined (n w M e E : V) :
    𝚺ᴬ₀.DefinableRel₃ (PackedLookup s R n w M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PackedLookup Lookup Address OverlapMask Common
  definability

instance table_eval_defined (n w N M e E : V) :
    𝚺ᴬ₀.DefinableRel₃ (EvalTable s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴬ₀.DefinableRel₃ (fun p y u => ∃ v < N, A v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < p%n ∧ PackedLookup s R n w M e E p u l) ∨ (¬l < p%n ∧ digit l y = 1)))
  definability

instance predictL_defined (n w N M e E : V) :
    𝚺ᴬ₀.DefinableRel (PredictL s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PredictL
  definability

instance predictR_defined (n w N M e E : V) :
    𝚺ᴬ₀.DefinableRel (PredictR s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PredictR
  definability

end Uniform

theorem BadSlice.predict [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
    [𝚺ᴬ₀.DefinablePred P] [𝚺ᴬ₀.DefinablePred A]
    (bad : BadSlice s P A n w t N M S W k j y y₀ y₁)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (d : Design n w t e s) (hj : j < n) (ht : Exponential t S)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (rank : ∀ m < M, MaskRank w m (R m)) (l₀ : y₀ < N) (l₁ : y₁ < N)
    (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    Predictable (PredictL s R A n w N M e E) (PredictR s R A n w N M e E)
      P (predictorSize n N D) M W k := by
  obtain ⟨c, hc, adv⟩ := bad.tables room short d hj ht hm he hd rank h₀ h₁
  rcases adv with pos | neg
  · obtain ⟨lt, l, r⟩ := predictor_code hj hc l₀ l₁ s R A w M e E
    exact ⟨_, lt, by rw [l, r]; exact pos⟩
  · obtain ⟨lt, l, r⟩ := predictor_code hj hc l₁ l₀ s R A w M e E
    exact ⟨_, lt, by rw [l, r]; exact neg⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
