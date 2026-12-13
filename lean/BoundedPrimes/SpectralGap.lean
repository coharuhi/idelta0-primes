import BoundedPrimes.GapBound

/-! The spectral inequality (12) in numerator units for any bounded suffix mean tree. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

lemma motion_size (hl : 2 ≤ l) :
    2 ≤ 2*l ∧ l-2 ≤ 2*l ∧ shiftLength l ≤ 2*(2*l) := by
  have t : l ≤ 2*l := by rw [two_mul]; exact le_self_add
  exact ⟨hl.trans t,(sub_le_self l 2).trans t,
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (sub_le_self l 2))⟩

lemma pay_space (hl : 2 ≤ l) (space : payBound (2*l*b)*(2*l+1) ≤ R) :
    payBound (2*l*b) ≤ R ∧ (l-2)*(b*b+b*b)*(2*l+1) ≤ R := by
  have t := (motion_size hl).2.1
  have h : 2*l ≤ 2*(2*l) := by rw [two_mul (2*l)]; exact le_self_add
  have v := test_room (b := b) h
  have one : 1 ≤ 2*l := one_lt_two.le.trans (motion_size hl).1
  have le : l-2 ≤ 2*l*(2*l) := t.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
  have short : (l-2)*(b*b+b*b) ≤ payBound (2*l*b) := by
    rw [mul_comm (l-2)]
    exact (Arithmetic.mul_le_mul_left le).trans v
  refine ⟨?_,(Arithmetic.mul_le_mul_right short).trans space⟩
  rw [mul_add,mul_one] at space
  exact le_add_self.trans space

theorem MeanTree.motion_frame (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) :
    MotionFrame l N R D W b (2*l*b) (2*P (2*l) 0) (fun y => 2*P 0 y) P := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have t := (motion_size hl).1
  have l₂ := (interior_size hn hl).1
  have ln := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have lq : Brief (b*b+b*b) := by rw [← two_mul]; exact l₂.mul (small.mul small)
  have h : 2*l ≤ 2*(2*l) := by rw [two_mul (2*l)]; exact le_self_add
  have room := (test_room (b := b) h).trans (pay_space hl space).1
  have := tree.graph.1
  have := tree.graph.2
  exact ⟨⟨hn,fam,lq,room,tree.graph,suf,fun i hi => cap i hi.le⟩,hl,by definability,
    fun y hy => times_le t (cap _ (Arithmetic.zero_le _) y hy),
    times_le t (cap _ le_rfl _ hn.range_pos),
    le_mul_of_one_le_left (Arithmetic.zero_le _) (one_lt_two.le.trans t),
    Arithmetic.mul_le_mul_right (motion_size hl).2.1,payBound_short l₂ (ln.mul small),space⟩

noncomputable def spectralError (l b D W E : V) :=
  gapFee l b (2*l*b) D + W*D*residual (2*l*b) (2*l*(2*E))

theorem spectral_gap (hn : Exponential (2*l) N) (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) (sh : ShiftFamily l N T) :
    let c := 2*P (2*l) 0
    let x := fun y => 2*f y
    MeanLE (2*l) N (W*D) (spectralError l b D W E)
      (fun y => 2*posNorm (x y) c + dirN hn T x y)
      (fun y => 2*negNorm (x y) c + dirP hn T x y) := by
  have h := tree.motion_frame suf hn hl fam small cap space
  have g := h.gap sh ((test_room (motion_size hl).2.2).trans (pay_space hl space).1)
    (pay_space hl space).2 (E := 2*l*(2*E)) (fun y hy => by
      rw [tree.leaf y hy]
      exact tree.telescope suf hn hy)
  apply g.weaken
  intro y hy
  have z (i : V) := tree.leaf _ (sh.shear i y hy).1
  have s (i : V) := tree.leaf _ (flipAt_spec hn i y).1
  simp only [dirP,dirN,motionP,motionN,fourSum,tree.leaf y hy,z,s]
  exact (add_comm _ _).le

end FFL.FirstOrder.Arithmetic.BoundedPrimes
