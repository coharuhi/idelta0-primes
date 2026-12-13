import BoundedPrimes.ComplementTree

/-! Get the lower bound on a single mean by applying pair mixing to a complement and the entire cube. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma complement_sum (lc : Brief c) (df : DefinableBoundedFunction₁ f)
    (bound : ∀ i < c, f i ≤ D) :
    total c f + total c (fun i => D-f i) = c*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dg : DefinableBoundedFunction₁ (fun i => D-f i) := by definability
  apply ((lc.tot df).add (lc.tot dg)).unique
  apply (sum_constant c D).congr
  intro i hi
  exact ((add_comm _ _).trans (sub_add_self_of_le (bound i hi))).symm

lemma complement_rate (pD : 0 < D) (pr : r ≤ D) (tot : u+v = c*D)
    (mix : K*D*v ≤ c*(K*(D-r)*D+H*D^2)) :
    K*c*r ≤ K*u+c*H*D := by
  apply (mul_le_mul_iff_right₀ pD).mp
  apply le_of_balance mix
  calc
    _ = c*K*D*(D-r+r) + c*H*D^2 := by grind only
    _ = K*D*(u+v) + c*H*D^2 := by rw [sub_add_self_of_le pr,tot]; grind only
    _ = _ := by grind only

theorem PairMix.marginal (mix : PairMix n N K H q c Z₀) (hn : Exponential n N)
    (lc : Brief c) (many : 2 ≤ q) (hi : i < q)
    (pD : 0 < D) (pw : 0 < W) (prec : n*K ≤ W)
    (dA : 𝚺ᴬ₀.DefinablePred A) (left : Estimates A n N D W P)
    (images : FamilyTree (fun a y => A (Z₀ i a y)) n N c D W G) :
    K*c*P n 0 ≤ K*total c (fun a => G a n 0) + c*H*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have other : ∃ j < q, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,one_lt_two.trans_le many,by rw [e]; exact zero_ne_one⟩
    · exact ⟨0,zero_lt_two.trans_le many,e⟩
  obtain ⟨j,hj,ne⟩ := other
  have notA : 𝚺ᴬ₀.DefinablePred (fun y => ¬A y) := by definability
  have all : 𝚺ᴬ₀.DefinablePred (fun _ : V => True) := by definability
  have comp := images.complement
    (Y := fun a y => (¬ A (Z₀ i a y)) ∧ (fun _ : V => True) (Z₀ j a y))
    (fun _ _ _ _ => ⟨fun e => ⟨e,trivial⟩,fun e => e.1⟩)
  have m := mix i hi j hj ne D W pw prec _ _ notA all _ _ _
    left.complement (full_tree n N D W) comp
  have eq := complement_sum lc (family_column images.1 n 0)
    (D := D) (fun a ha => (images.2 a ha).1.range n le_rfl 0 hn.range_pos)
  exact complement_rate pD (left.range n le_rfl 0 hn.range_pos) eq m

end FFL.FirstOrder.Arithmetic.BoundedPrimes
