import BoundedPrimes.LagrangeFactor

/-! Grid locations in mixed notation. Read a row in base s, then store its digits in field slots. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}


noncomputable def gridLocation (s p : V) : ℕ → V → V
  | 0, _ => 0
  | k+1, i => gridLocation s p k (i%s^k) + p^k*(i/s^k)

def MatchesGrid (w p s : V) : ℕ → V → V → Prop
  | 0, _, _ => True
  | k+1, i, x => MatchesGrid w p s k (i%s^k) x ∧ slot w p x (k : V) = i/s^k

theorem grid_location_defined (s p : V) (k : ℕ) :
    DefinableBoundedFunction₁ (gridLocation s p k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction k with
  | zero =>
    change DefinableBoundedFunction₁ (fun _ : V => (0 : V))
    definability
  | succ k ih =>
    have := ih.1
    have := ih.2
    let B := s^k
    let D := p^k
    change DefinableBoundedFunction₁ (fun i => gridLocation s p k (i%B) + D*(i/B))
    definability

instance grid_location_bounded (s p : V) (k : ℕ) : Bounded₁ (gridLocation s p k) :=
  (grid_location_defined s p k).1
instance grid_location_formula (s p : V) (k : ℕ) :
    𝚺ᴬ₀.DefinableFunction₁ (gridLocation s p k) := (grid_location_defined s p k).2

lemma grid_stable {k : ℕ} (matchx : MatchesGrid w p s k i x)
    (same : ∀ j < (k : V), slot w p y j = slot w p x j) :
    MatchesGrid w p s k i y := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    rw [MatchesGrid] at matchx ⊢
    rw [Nat.cast_succ] at same
    exact ⟨ih matchx.1 (fun j hj => same j (lt_succ_iff_le.mpr hj.le)),
      (same _ (lt_add_one _)).trans matchx.2⟩

lemma grid_digit_lt {k : ℕ} (hi : i < s^(k+1)) : i/s^k < s :=
  div_lt_of_lt_mul (by rwa [mul_comm,← pow_succ])

theorem grid_location (hp : Exponential w p) (pos : 0 < s) (below : s < p)
    (k : ℕ) (hi : i < s^k) : gridLocation s p k i < p^k ∧
      MatchesGrid w p s k i (gridLocation s p k i) := by
  induction k generalizing i with
  | zero => exact ⟨by simp [gridLocation],trivial⟩
  | succ k ih =>
    obtain ⟨lt,e⟩ := ih (mod_lt i (pow_pos pos k))
    obtain ⟨bound,last,keep⟩ := slot_append hp (power_scale hp k) lt ((grid_digit_lt hi).trans below)
    rw [gridLocation,MatchesGrid,pow_succ]
    exact ⟨bound,grid_stable e keep,last⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
