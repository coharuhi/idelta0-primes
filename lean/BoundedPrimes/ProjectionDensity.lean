import BoundedPrimes.HighTree

/-! One-block density in integer units. The upper estimate for each projected image may use any containing predicate. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {G₀ : V → V → V → V}

noncomputable def densityLoss (q H : V) := unionLoss q H + q

lemma section_price (hn : Exponential n N) (hk : Exponential k q) (lq : Brief q)
    (tree : Estimates A (n+k) (N*q) D W P) (hr : SuffixOnly (n+k) (N*q) P)
    (pw : 0 < W) (prec : k*K ≤ W) :
    K*(q*P (n+k) 0) ≤ K*total q (fun i => P n (0+N*i)) + q*D := by
  have a := high_compare hn hk lq tree hr
  apply root_precision pw prec
  rw [mul_left_comm W q]
  exact le_of_not_gt (fun bad => a (.inl bad))

theorem one_block_density (hn : Exponential n N) (hk : Exponential k q)
    (lq : Brief q) (lc : Brief c) (pc : 0 < c) (many : 2 ≤ q)
    (mix : PairMix n N K H q c Z₀) (dz : DefinableBoundedFunction₃ Z₀)
    (pD : 0 < D) (pw : 0 < W) (prec : (n+k)*K ≤ W)
    (fam : TestSupply n N (c*(q*q)) D W)
    (dA : 𝚺ᴬ₀.DefinablePred A) (tree : Estimates A (n+k) (N*q) D W P)
    (hr : SuffixOnly (n+k) (N*q) P)
    (bound : ImageBound (fun i y => A (y+N*i)) Z₀ n N D W q c t) :
    K*D*(q*P (n+k) 0) ≤ K*D*t + K*(q*q)*t^2 + densityLoss q H*D^2 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dX : 𝚺ᴬ₀.DefinableRel (fun i y => A (y+N*i)) := by definability
  have sec := slice_tree (A := fun i y => A (y+N*i)) hn hk
    (tree.relabel (fun y _ => by
      rw [add_comm,div_add_mod])) hr
  have u := bound.sum_sections mix hn lq lc pc many pD pw
    ((Arithmetic.mul_le_mul_right le_self_add).trans prec) dX dz sec fam
  have v := section_price hn hk lq tree hr pw ((Arithmetic.mul_le_mul_right le_add_self).trans prec)
  have low : D*(K*(q*P (n+k) 0)) ≤
      D*(K*total q (fun i => P n (0+N*i)) + q*D) := Arithmetic.mul_le_mul_left v
  unfold densityLoss
  exact le_of_balance (add_le_add u low) (by grind only)

variable {F : WordField b} {Y₀ : V → V → V → V} {hm : Exponential (2*l) N}

def ProjectBound (F : WordField b) (Y : V → V → V → V) (s l N q D W t : V)
    (A : V → Prop) : Prop :=
  ∀ a < b*b, ∃ (C : V → Prop) (P : V → V → V),
    Estimates C (2*l) N D W P ∧ P (2*l) 0 ≤ t ∧
      ∀ x < N*q, ∀ y, A x → OneBlock F Y N s a x y → C y

theorem ProjectBound.sections {T : V → V → V} (paths : WordPaths hm s T Y₀)
    (bound : ProjectBound F Y₀ s l N q D W t A) :
    ImageBound (fun i y => A (y+N*i)) (sectionWalk F Y₀ s) (2*l) N D W q (b*b) t := by
  intro a ha
  obtain ⟨C,P,tree,lt,inc⟩ := bound a ha
  refine ⟨C,P,tree,lt,?_⟩
  intro i hi y hy g
  have range : sectionWalk F Y₀ s i a y < N := paths.range _ _ _
  apply inc _ (pack_lt range hi) y g
  unfold OneBlock
  rw [high_pack range,low_pack range]
  exact ⟨hy,rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
