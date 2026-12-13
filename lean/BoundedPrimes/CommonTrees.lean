import BoundedPrimes.DensityBudget

/-! Use one denominator at every depth. Restrict an estimate to its low cube and enlarge the denominator by any factor. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

theorem Estimates.low_cube (hn : Exponential n N) (hk : Exponential k K) (fit : k ≤ n)
    (tree : Estimates A n N D W P) : Estimates A k K D W P := by
  have size := hk.monotone_le hn fit
  refine ⟨tree.bounded,tree.formula,fun _ hj _ hi =>
    tree.range _ (hj.trans fit) _ (hi.trans_le size),
    fun _ hi => tree.leaves _ (hi.trans_le size),?_⟩
  intro j hj y hy x hx z hz u v
  have lift {a : V} {p : Prop} (ha : a < K) (f : Force k j y a p) : Force n j y a p := by
    intro i _
    rcases lt_or_ge i k with hi|hi
    · exact f i hi
    · rw [digit_above hk ha hi,digit_above hk hy hi]
      simp [(hj.trans_le hi).ne']
  exact tree.step j (hj.trans_le fit) _ (hy.trans_le size) _ (hx.trans_le size)
    _ (hz.trans_le size) (lift hx u) (lift hz v)

theorem SuffixOnly.low_cube (hn : Exponential n N) (hk : Exponential k K) (fit : k ≤ n)
    (h : SuffixOnly n N P) : SuffixOnly k K P := by
  have size := hk.monotone_le hn fit
  intro j hj y hy z hz e
  apply h j (hj.trans fit) y (hy.trans_le size) z (hz.trans_le size)
  intro i _ lt
  rcases lt_or_ge i k with hi|hi
  · exact e i hi lt
  · rw [digit_above hk hy hi,digit_above hk hz hi]

theorem TestSupply.low_cube (hn : Exponential n N) (hk : Exponential k K) (fit : k ≤ n)
    (fam : TestSupply n N c D W) : TestSupply k K c D W := by
  intro X dx
  obtain ⟨G,d,u⟩ := fam X dx
  exact ⟨G,d,fun i hi =>
    ⟨(u i hi).1.low_cube hn hk fit,(u i hi).2.low_cube hn hk fit⟩⟩

lemma apart_scale (a : V) (h : ¬ Apart d x y) : ¬ Apart (a*d) (a*x) (a*y) := by
  have lo : x ≤ y+d := le_of_not_gt (fun bad => h (.inl bad))
  have up : y ≤ x+d := le_of_not_gt (fun bad => h (.inr bad))
  unfold Apart
  rw [← mul_add,← mul_add]
  exact fun bad => bad.elim (Arithmetic.mul_le_mul_left lo).not_gt (Arithmetic.mul_le_mul_left up).not_gt

theorem Estimates.enlarge (h : Estimates A n N D W P) (a : V) :
    Estimates A n N (a*D) W (fun j y => a*P j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have d : DefinableBoundedFunction₂ (fun j y => a*P j y) := by definability
  refine ⟨d.1,d.2,fun _ hj _ hy => Arithmetic.mul_le_mul_left (h.range _ hj _ hy),
    fun y hy => by rw [h.leaves y hy,mul_assoc],?_⟩
  intro j hj y hy x hx z hz u v
  have e := apart_scale a (h.step j hj y hy x hx z hz u v)
  rw [mul_left_comm a 2,mul_left_comm a 2,mul_left_comm a W,mul_add a,
    mul_left_comm a W,mul_left_comm a W] at e
  exact e

theorem TestSupply.enlarge (h : TestSupply n N c D W) (a : V) : TestSupply n N c (a*D) W := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro X dx
  obtain ⟨G,d,u⟩ := h X dx
  have := d.1
  have := d.2
  refine ⟨fun i j y => a*G i j y,by definability,?_⟩
  exact fun i hi => ⟨(u i hi).1.enlarge a,fun _ hj _ hy _ hz e =>
    congrArg (a*·) ((u i hi).2 _ hj _ hy _ hz e)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
