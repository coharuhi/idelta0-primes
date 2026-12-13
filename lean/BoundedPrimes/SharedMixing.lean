import BoundedPrimes.CommonScale

/-! All shrinking cubes can use the very same field. The estimate holds for any common scale with enough precision. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {F : WordField b} {Z₀ : V → V → V → V}

def PairMix (n N K H q R : V) (Z : V → V → V → V) : Prop :=
  ∀ i < q, ∀ j < q, i ≠ j → ∀ D W, 0 < W → n*K ≤ W →
    ∀ A C : V → Prop, 𝚺ᴬ₀.DefinablePred A → 𝚺ᴬ₀.DefinablePred C →
    ∀ P Q G, Estimates A n N D W P → Estimates C n N D W Q →
    FamilyTree (fun a y => A (Z i a y) ∧ C (Z j a y)) n N R D W G →
      K*D*total R (fun a => G a n 0) ≤ R*(K*P n 0*Q n 0+H*D^2)

noncomputable def sectionWalk (F : WordField b) (Y : V → V → V → V) (L i a y : V) :=
  Y (F.walkWord i a) L y

theorem section_walk_defined (F : WordField b) (dY : DefinableBoundedFunction₃ Z₀) (L : V) :
    DefinableBoundedFunction₃ (sectionWalk F Z₀ L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dY.1
  have := dY.2
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  unfold sectionWalk
  definability

lemma precision_floor (hn : 1 ≤ n) (K : V) : n*K ≤ walkPrecision n K := by
  have hi : (1 : V) ≤ 49680 := le_self_add.trans_eq (show (1 : V)+49679 = 49680 by grind only)
  exact Arithmetic.mul_le_mul_right
    ((n_le_fourth hn).trans (le_mul_of_one_le_left (Arithmetic.zero_le _) hi))

lemma walk_predicate (dg : DefinableBoundedFunction₃ Z₀) (dA : 𝚺ᴬ₀.DefinablePred A) (L : V) :
    𝚺ᴬ₀.DefinableRel (fun z y => A (Z₀ z L y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  definability

lemma pair_predicate (dg : DefinableBoundedFunction₃ Z₀) (dA : 𝚺ᴬ₀.DefinablePred A)
    (dC : 𝚺ᴬ₀.DefinablePred C) (i j : V) :
    𝚺ᴬ₀.DefinableRel (fun a y => A (Z₀ i a y) ∧ C (Z₀ j a y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  definability

set_option maxHeartbeats 600000 in
theorem shared_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (F : WordField b) (lb : Brief b)
    (hb : Exponential (4*(256*J)) b) (hq : q < b) :
    let L := 256*J
    ∃ T Y, ShiftFamily l N T ∧ WordPaths hn L T Y ∧
      PairMix (2*l) N K (12+2*L+10) q (b*b) (sectionWalk F Y L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have one : Brief (1 : V) := by simpa using (standard_brief (V := V) 1)
  obtain ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,_,_,_,_,ae,hr,go⟩ :=
    intersection_mixing hn hl power hk lb one
  obtain ⟨Y,paths⟩ := prescribed_walks hn sh hb
  refine ⟨T,Y,sh,paths,?_⟩
  intro i hi j hj ne D W pw lw A C dA dC P Q G left right pairs
  have pair := F.uniform_walk_words hq hi hj ne
  obtain ⟨r,s,g,rt,st,gt,mix⟩ := go _ _ _ _ A C
    (fun z y => A (Y z (256*J) y)) (fun z y => C (Y z (256*J) y)) pair
    (paths.test sh hb lb dA) (paths.test sh hb lb dC)
    (fun _ hy => paths.count_zero _ _ hy) (fun _ hy => paths.count_zero _ _ hy)
    (walk_predicate paths.graph dA _) (walk_predicate paths.graph dC _)
    (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [mul_one] at gt mix
  have low := (precision_floor ((one_lt_two.le.trans hl).trans (double_le l)) K).trans ae
  have base : 2*l*K*(b*d) ≤ e*d*b :=
    (show 2*l*K*(b*d) ≤ e*(b*d) from Arithmetic.mul_le_mul_right low).trans_eq (by ac_rfl)
  have hX := pair_predicate (section_walk_defined F paths.graph (256*J)) dA dC i j
  exact common_intersection hn (lb.mul lb) (mul_pos (mul_pos he hd) hb.range_pos) hσ pw hρ
    power.range_pos base lw hr hX hX (fun _ _ _ _ => id) left right pairs rt st gt mix

end FFL.FirstOrder.Arithmetic.BoundedPrimes
