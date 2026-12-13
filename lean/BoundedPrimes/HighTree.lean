import BoundedPrimes.LabelUnion

/-! Above the low n levels the same tree averages the roots of the q contiguous sections. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma high_force (hn : Exponential n N) (hk : Exponential k q)
    {b : Prop} (g : Force k j x y b) :
    Force (n+k) (n+j) (0+N*x) (0+N*y) b := by
  intro i hi
  rcases lt_or_ge i n with low|low
  · have ne : i ≠ n+j := (low.trans_le le_self_add).ne
    rw [low_digit hn hn.range_pos low,low_digit hn hn.range_pos low]
    simp [ne]
  have eq : n+(i-n) = i := (add_comm _ _).trans (sub_add_self_of_le low)
  have lt : i-n < k := (add_lt_add_iff_left n).mp (eq.trans_lt hi)
  have ife : i = n+j ↔ i-n = j := by
    constructor
    · intro h
      exact add_left_cancel (eq.trans h)
    · intro h
      rw [← h,eq]
  rw [high_digit hn hk hn.range_pos low hi,high_digit hn hk hn.range_pos low hi,g _ lt]
  simp only [ne_eq,ife]

noncomputable def highPart (N n : V) (P : V → V → V) (j y : V) :=
  P (n+j) (0+N*y)

theorem high_average (hn : Exponential n N) (hk : Exponential k q)
    (tree : Estimates A (n+k) (N*q) D W P) :
    AverageTree q D (asTree hk W (highPart N n P)) := by
  let f := asTree hk W (highPart N n P)
  have step (z : V) (hz : 0 < z) (lt : z < q) :
      ¬ Apart (2*D) (2*f z) (f (2*z)+f (2*z+1)) := by
    obtain ⟨j,hj,eq,a,b,u,v⟩ := node_children hk hz lt
    unfold f asTree highPart
    rw [eq,a,b,← add_assoc]
    exact tree.step (n+j) (add_lt_add_right hj _)
      _ (pack_lt hn.range_pos (padded_spec hk _).1)
      _ (pack_lt hn.range_pos (padded_spec hk _).1)
      _ (pack_lt hn.range_pos (padded_spec hk _).1)
      (high_force hn hk u) (high_force hn hk v)
  constructor
  · intro z hz lt
    simpa only [add_zero,zero_add,mul_zero] using
      (le_of_not_gt (fun b => step z hz lt (Or.inl b)) :
        2*f z ≤ f (2*z)+f (2*z+1)+2*D)
  · intro z hz lt
    simpa only [add_zero,zero_add,mul_zero] using
      (le_of_not_gt (fun b => step z hz lt (Or.inr b)) :
        f (2*z)+f (2*z+1) ≤ 2*f z+2*D)

theorem high_compare (hn : Exponential n N) (hk : Exponential k q) (lq : Brief q)
    (tree : Estimates A (n+k) (N*q) D W P) (hr : SuffixOnly (n+k) (N*q) P) :
    ¬ Apart (k*(q*D)) (q*(W*P (n+k) 0)) (W*total q (fun i => P n (0+N*i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := tree.bounded
  have := tree.formula
  have d : DefinableBoundedFunction₁ (fun i => P n (0+N*i)) := by definability
  obtain ⟨R,run,e⟩ := lq.tot d
  have := run.bounded
  have := run.formula
  have dn := node_defined (R := R) q
  have dr : DefinableBoundedFunction₁ (asTree hk W (highPart N n P)) := by
    unfold asTree highPart
    definability
  have ex : AverageTree q 0 (node q R) := by
    constructor <;> intro z hz lz <;> simp [node_step hk.range_pow2 run hz lz]
  have comp := AverageTree.bound hk (tree_scale_def dr q) (tree_scale_def dn W)
    ((high_average hn hk tree).times q) (times_exact ex W) (fun i hi => by
      obtain ⟨a,b⟩ := node_leaf_word hk hi
      rw [asTree,highPart,a,b,add_zero,node_leaf hk.range_pow2 run hi]
      ac_rfl)
  have root : asTree hk W (highPart N n P) 1 = W*P (n+k) 0 := by
    rw [asTree,highPart,log_one,sub_zero,
      hr.root (pack_lt hn.range_pos (padded_spec hk 1).1) (mul_pos hn.range_pos hk.range_pos)]
  rwa [add_zero,root,node_root run,e] at comp

end FFL.FirstOrder.Arithmetic.BoundedPrimes
