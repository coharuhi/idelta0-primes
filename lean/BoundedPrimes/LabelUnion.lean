import BoundedPrimes.CollisionBound

/-! Sum over all labels and all sections at a common precision, then cancel the number of labels. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {G₀ : V → V → V → V}

theorem PairMix.all_marginals (mix : PairMix n N K H q c Z₀)
    (hn : Exponential n N) (lq : Brief q) (lc : Brief c) (many : 2 ≤ q)
    (pD : 0 < D) (pw : 0 < W) (prec : n*K ≤ W) (dx : 𝚺ᴬ₀.DefinableRel X)
    (rows : FamilyTree X n N q D W G) (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G₀) :
    K*c*total q (fun i => G i n 0) ≤
      K*total c (fun a => total q (fun i => tableRoot G₀ n c i a)) + q*(c*H*D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  rw [← lq.swap lc hits.roots]
  apply lq.linear_bound (family_column rows.1 n 0) (lc.family hits.roots)
  intro i hi
  have d : 𝚺ᴬ₀.DefinablePred (X i) := by definability
  exact mix.marginal hn lc many hi pD pw prec d (rows.2 i hi).1 (hits.row hi)

theorem ImageBound.all_unions (bound : ImageBound X Z₀ n N D W q c t) (hn : Exponential n N)
    (lq : Brief q) (lc : Brief c) (pw : 0 < W) (prec : n*K ≤ W)
    (dx : 𝚺ᴬ₀.DefinableRel X) (dz : DefinableBoundedFunction₃ Z₀)
    (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G₀)
    (pairs : RectangleTrees (Collide X Z₀ q) n N (q*q) c D W G') :
    K*total c (fun a => total q (fun i => tableRoot G₀ n c i a)) ≤
      K*total (q*q) (fun p => total c (tableRoot G' n c p)) + c*(K*t+(q+(1+q*q))*D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  rw [(lq.mul lq).swap lc pairs.roots]
  apply lc.linear_bound (lq.family (matrix_flip hits.roots))
    ((lq.mul lq).family (matrix_flip pairs.roots))
  intro a ha
  obtain ⟨A,P,tree,lt,inc⟩ := bound a ha
  have d : 𝚺ᴬ₀.DefinableRel (fun i y => MovedEvent X Z₀ i a y) := by
    unfold MovedEvent
    definability
  have e := root_union hn lq pw prec d inc tree (hits.column ha) (pairs.column ha)
  rw [mul_add] at e
  unfold tableRoot
  exact e.trans ((add_le_add_left (add_le_add_left
    (show K*P n 0 ≤ K*t from Arithmetic.mul_le_mul_left lt) _) _).trans_eq (by ac_rfl))

noncomputable def unionLoss (q H : V) :=
  q*H+(q+(1+q*q))+q*q*(3*H+6)

lemma cancel_labels (pc : 0 < c)
    (single : K*c*r ≤ K*x+q*(c*H*D))
    (cover : K*x ≤ K*y+c*(K*t+(q+(1+q*q))*D))
    (pair : K*D*y ≤ q*q*(c*(K*t^2+(3*H+6)*D^2))) :
    K*D*r ≤ K*D*t + K*(q*q)*t^2 + unionLoss q H*D^2 := by
  have e := single.trans (add_le_add_left cover _)
  apply (mul_le_mul_iff_right₀ pc).mp
  have u : D*(K*c*r) ≤ D*(K*y+c*(K*t+(q+(1+q*q))*D)+q*(c*H*D)) :=
    Arithmetic.mul_le_mul_left e
  unfold unionLoss
  exact le_of_balance (add_le_add u pair) (by grind only)

theorem ImageBound.sum_sections (bound : ImageBound X Z₀ n N D W q c t)
    (mix : PairMix n N K H q c Z₀) (hn : Exponential n N)
    (lq : Brief q) (lc : Brief c) (pc : 0 < c) (many : 2 ≤ q)
    (pD : 0 < D) (pw : 0 < W) (prec : n*K ≤ W)
    (dx : 𝚺ᴬ₀.DefinableRel X) (dz : DefinableBoundedFunction₃ Z₀)
    (rows : FamilyTree X n N q D W G)
    (fam : TestSupply n N (c*(q*q)) D W) :
    K*D*total q (fun i => G i n 0) ≤ K*D*t + K*(q*q)*t^2 + unionLoss q H*D^2 := by
  have le : q ≤ q*q := le_mul_of_one_le_left (Arithmetic.zero_le _) (one_lt_two.le.trans many)
  obtain ⟨_,hits⟩ := (fam.restrict (Arithmetic.mul_le_mul_left le)).rectangle (moved_event_defined dx dz)
  obtain ⟨_,pairs⟩ := fam.rectangle (collide_defined dx dz q)
  have small (i : V) (hi : i < q) :=
    bound.section_bound mix hn lc pc many pD pw prec dx rows hits hi
  apply cancel_labels pc (mix.all_marginals hn lq lc many pD pw prec dx rows hits)
    (bound.all_unions hn lq lc pw prec dx dz hits pairs)
  exact (lq.mul lq).scale_bound (lc.family pairs.roots)
    (fun _ hi => mix.collision hn lc many pw prec dx rows small pairs hi)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
