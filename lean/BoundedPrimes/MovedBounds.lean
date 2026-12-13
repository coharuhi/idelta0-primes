import BoundedPrimes.RectangleTrees

/-! Uniform upper bounds on projected images imply an upper bound on each input section via the marginal inequality. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma Brief.linear_bound (lc : Brief c) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (h : ∀ a < c, x*f a ≤ y*g a+t) :
    x*total c f ≤ y*total c g+c*t :=
  ((lc.tot df).scale x).mono (((lc.tot dg).scale y).add (sum_constant _ _)) h

lemma Brief.scale_bound (lc : Brief c) (df : DefinableBoundedFunction₁ f)
    (h : ∀ a < c, x*f a ≤ t) :
    x*total c f ≤ c*t := ((lc.tot df).scale x).bound h

def ImageBound (X : V → V → Prop) (Z : V → V → V → V) (n N D W q c t : V) : Prop :=
  ∀ a < c, ∃ (A : V → Prop) (P : V → V → V), Estimates A n N D W P ∧ P n 0 ≤ t ∧
    ∀ i < q, ∀ y < N, MovedEvent X Z i a y → A y

theorem ImageBound.moved (bound : ImageBound X Z₀ n N D W q c t) (hn : Exponential n N)
    (pw : 0 < W) (prec : n*K ≤ W) (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G)
    (hi : i < q) (ha : a < c) :
    K*tableRoot G n c i a ≤ K*t+2*D := by
  obtain ⟨_,_,tree,lt,inc⟩ := bound a ha
  have e := (hits.tree i hi a ha).1.monotone tree hn (inc i hi) le_rfl hn.range_pos
  rw [← two_mul] at e
  exact (root_precision pw prec e).trans (add_le_add_left (Arithmetic.mul_le_mul_left lt) _)

theorem ImageBound.section_bound (bound : ImageBound X Z₀ n N D W q c t)
    (mix : PairMix n N K H q c Z₀) (hn : Exponential n N) (lc : Brief c)
    (pc : 0 < c) (many : 2 ≤ q) (pD : 0 < D) (pw : 0 < W) (prec : n*K ≤ W)
    (dx : 𝚺ᴬ₀.DefinableRel X) (rows : FamilyTree X n N q D W G')
    (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G) (hi : i < q) :
    K*G' i n 0 ≤ K*t+(H+2)*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (X i) := by definability
  have r := mix.marginal hn lc many hi pD pw prec d (rows.2 i hi).1 (hits.row hi)
  have v := lc.scale_bound (matrix_row hits.roots i)
    (fun a ha => bound.moved hn pw prec hits hi ha)
  apply (mul_le_mul_iff_right₀ pc).mp
  have e := r.trans (add_le_add_left v _)
  exact le_of_balance e (by grind only)

lemma section_product (hx : x ≤ D) (hy : y ≤ D)
    (u : K*x ≤ K*t+(H+2)*D) (v : K*y ≤ K*t+(H+2)*D) :
    K*x*y ≤ K*t^2+2*(H+2)*D^2 := by
  rcases le_total t D with e|e
  · have u' : K*x*y ≤ (K*t+(H+2)*D)*y := Arithmetic.mul_le_mul_right u
    have v' : t*(K*y) ≤ t*(K*t+(H+2)*D) := Arithmetic.mul_le_mul_left v
    have a : (H+2)*D*y ≤ (H+2)*D*D := Arithmetic.mul_le_mul_left hy
    have b : (H+2)*D*t ≤ (H+2)*D*D := Arithmetic.mul_le_mul_left e
    exact le_of_balance (add_le_add (add_le_add u' v') (add_le_add a b)) (by grind only)
  · rw [mul_assoc,sq]
    exact (Arithmetic.mul_le_mul_left (times_le (hx.trans e) (hy.trans e))).trans le_self_add

end FFL.FirstOrder.Arithmetic.BoundedPrimes
