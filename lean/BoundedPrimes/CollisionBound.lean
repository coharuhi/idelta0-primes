import BoundedPrimes.MovedBounds

/-! A uniform bound for each ordered pair of projected sections, including the empty diagonal rows. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma empty_tree (n N D W : V) :
    Estimates (fun _ => False) n N D W (fun _ _ => 0) := by
  have e := (full_tree n N D W).complement
  simpa only [not_true,Arithmetic.sub_self] using e

lemma Estimates.miss (tree : Estimates A n N D W P)
    (hn : Exponential n N) (pw : 0 < W) (prec : n*K ≤ W) (miss : ∀ y < N, ¬A y) :
    K*P n 0 ≤ 2*D := by
  have e := tree.monotone (empty_tree n N D W) hn miss le_rfl hn.range_pos
  rw [← two_mul] at e
  simpa only [mul_zero,zero_add] using root_precision pw prec e

theorem PairMix.collision (mix : PairMix n N K H q c Z₀)
    (hn : Exponential n N) (lc : Brief c) (many : 2 ≤ q) (pw : 0 < W) (prec : n*K ≤ W)
    (dx : 𝚺ᴬ₀.DefinableRel X) (rows : FamilyTree X n N q D W G)
    (small : ∀ i < q, K*G i n 0 ≤ K*t+(H+2)*D)
    (pairs : RectangleTrees (Collide X Z₀ q) n N (q*q) c D W G') (hi : i < q*q) :
    K*D*total c (tableRoot G' n c i) ≤ c*(K*t^2+(3*H+6)*D^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have lo := mod_lt i (zero_lt_two.trans_le many)
  have up := div_lt_of_lt_mul hi
  by_cases e : i%q = i/q
  · apply lc.scale_bound (matrix_row pairs.roots i)
    intro a ha
    have u := (pairs.tree i hi a ha).1.miss hn pw prec (by
      intro y _ h
      exact h.1 e)
    have v : D*(K*G' (a+c*i) n 0) ≤ D*(2*D) := Arithmetic.mul_le_mul_left u
    change K*D*G' (a+c*i) n 0 ≤ _
    rw [mul_comm K D,mul_assoc]
    exact v.trans (le_self_add.trans_eq
      (show D*(2*D)+(K*t^2+(3*H+4)*D^2) = K*t^2+(3*H+6)*D^2 by grind only))
  have grp : FamilyTree (fun a y => X (i%q) (Z₀ (i%q) a y) ∧ X (i/q) (Z₀ (i/q) a y))
      n N c D W (fun a => G' (a+c*i)) := by
    refine ⟨(pairs.row hi).1,?_⟩
    intro a ha
    obtain ⟨g,h⟩ := pairs.tree i hi a ha
    exact ⟨g.relabel (fun _ _ => ⟨fun v => v.2,fun v => ⟨e,v⟩⟩),h⟩
  have dl : 𝚺ᴬ₀.DefinablePred (X (i%q)) := by definability
  have dr : 𝚺ᴬ₀.DefinablePred (X (i/q)) := by definability
  have left := (rows.2 _ lo).1
  have right := (rows.2 _ up).1
  have raw := mix _ lo _ up e D W pw prec _ _ dl dr _ _ _ left right grp
  have bound := section_product (left.range _ le_rfl _ hn.range_pos)
    (right.range _ le_rfl _ hn.range_pos) (small _ lo) (small _ up)
  refine raw.trans (Arithmetic.mul_le_mul_left ?_)
  exact (add_le_add_left bound _).trans (le_self_add.trans_eq
    (show K*t^2+2*(H+2)*D^2+H*D^2+2*D^2 = K*t^2+(3*H+6)*D^2 by grind only))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
