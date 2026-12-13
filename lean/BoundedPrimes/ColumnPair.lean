import BoundedPrimes.ColumnSetup

/-! Pack the two evaluated words at a field point and recover a pair of binary polynomials by agreement. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}

variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

def ColumnPair (F : WordField p) (w K h S t x z : V) : Prop :=
  ColumnState F w K h (x%K) t (z%S) ∧ ColumnState F w K h (x/K) t (z/S)

instance columnPair_defined (F : WordField p) (w K h S : V) :
    𝚺ᴬ₀.DefinableRel₃ (ColumnPair F w K h S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnPair
  definability

theorem ColumnSpace.pair (R : ColumnSpace p w K h S) (F : WordField p) (ht : t < p) (x : V) :
    ∃! z, z < S*S ∧ ColumnPair F w K h S t x z :=
  pair_outputs (R.pack F (x%K) ht) (R.pack F (x/K) ht)

theorem ColumnSpace.pair_ext (R : ColumnSpace p w K h S)
    (hx : x < K*K) (hy : y < K*K)
    (same : ∀ t < p, ∃ z, ColumnPair F w K h S t x z ∧ ColumnPair F w K h S t y z) : x = y := by
  have lo : x%K = y%K := by
    apply R.agree (F := F) (mod_lt _ R.hk.range_pos) (mod_lt _ R.hk.range_pos)
    intro t ht
    obtain ⟨z,u,v⟩ := same t ht
    exact ⟨z%S,u.1,v.1⟩
  have hi : x/K = y/K := by
    apply R.agree (F := F) (div_lt_of_lt_mul hx) (div_lt_of_lt_mul hy)
    intro t ht
    obtain ⟨z,u,v⟩ := same t ht
    exact ⟨z/S,u.2,v.2⟩
  exact (div_add_mod x K).symm.trans (by rw [lo,hi,div_add_mod])

def SmallRun (T : V → V → V → V → Prop) (w S r m t i a b : V) : Prop :=
  iterGraph (T t) (w*w+w*w) (S*S) m r 1 0 i a b

def ColumnBoundary (T : V → V → V → V → Prop) (w S r m t i a b : V) : Prop :=
  Boundary (Block (T t) (w*w+w*w) (S*S) m) (w*w+w*w) (S*S) m r 0 i a b

theorem column_boundary_defined (dt : 𝚺ᴬ₀.DefinableRel₄ T) (w S r m : V) :
    𝚺ᴬ₀.DefinableRel₄ (ColumnBoundary T w S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnBoundary Boundary Jump Block BlockRun
  definability

def ColumnTail (T : V → V → V → V → Prop) (w S r m t i v b : V) : Prop :=
  Block (T t) (w*w+w*w) (S*S) m (0+r*(i/r)) (i%r) v b

theorem column_tail_defined (dt : 𝚺ᴬ₀.DefinableRel₄ T) (w S r m : V) :
    𝚺ᴬ₀.DefinableRel₄ (ColumnTail T w S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnTail Block BlockRun
  definability

theorem small_run_defined (dt : 𝚺ᴬ₀.DefinableRel₄ T) (w S r m : V) :
    𝚺ᴬ₀.DefinableRel₄ (SmallRun T w S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := column_boundary_defined dt w S r m
  have := column_tail_defined dt w S r m
  unfold SmallRun
  simp only [iterGraph, Nat.zero_add, pow_one, ComposeBlocks]
  change 𝚺ᴬ₀.DefinableRel₄ (fun t i a b => ∃ v < S*S, ColumnBoundary T w S r m t (i/r) a v ∧
    ColumnTail T w S r m t i v b)
  definability

def ColumnRun (F : WordField p) (T : V → V → V → V → Prop)
    (w K h S r m x i y : V) : Prop :=
  ∀ t < p, ∃ a < S*S, ∃ b < S*S,
    ColumnPair F w K h S t x a ∧ SmallRun T w S r m t i a b ∧ ColumnPair F w K h S t y b

theorem column_run_defined (F : WordField p) (dt : 𝚺ᴬ₀.DefinableRel₄ T) (w K h S r m : V) :
    𝚺ᴬ₀.DefinableRel₃ (ColumnRun F T w K h S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := small_run_defined dt w S r m
  unfold ColumnRun
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
