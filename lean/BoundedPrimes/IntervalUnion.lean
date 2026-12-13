import BoundedPrimes.IntervalBook

/-! Subadditivity for short unions, with the whole comparison charged to one unit of error. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

theorem short_union_root (hn : Exponential n N) (lq : Brief q)
    (pw : 0 < ω) (prec : n*K ≤ ω) (pk : 0 < K)
    (de : B = Z*E) (price : (1+q)*Z ≤ K)
    {X : V → V → Prop} (dx : 𝚺ᴬ₀.DefinableRel X)
    (tree : Estimates A n N B ω P) (trees : FamilyTree X n N q B ω G)
    (cover : ∀ y < N, A y → ∃ i < q, X i y) :
    P n 0 ≤ total q (fun i => G i n 0)+E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have e := tree.mean_tree.compare (trees.aggregate lq dx) hn (a := 0) (by
    intro y hy
    rw [add_zero]
    apply Arithmetic.mul_le_mul_left
    by_cases h : A y
    · obtain ⟨i,hi,g⟩ := cover y hy h
      have : 𝚺ᴬ₀.DefinablePred (fun i => X i y) := by definability
      have v := (lq.choose_count (fun i => X i y)).entry_le hi
      change (truthBit (A y) : V) ≤ total q _
      rw [show (truthBit (A y) : V) = truthBit (X i y) by simp [truthBit,h,g]]
      exact v
    · simp [truthBit,h]) le_rfl 0 hn.range_pos
  rw [zero_add,show B+q*B = (1+q)*B by rw [add_mul,one_mul]] at e
  have h := root_precision pw prec e
  apply (mul_le_mul_iff_right₀ pk).mp
  rw [mul_add]
  apply h.trans
  apply add_le_add_right
  rw [de,← mul_assoc]
  exact Arithmetic.mul_le_mul_right price

def PartEvent (F : WordField b) (W : V → V → V → V) (N u s D t α m : V)
    (f : V → V) (a w k i : V) :=
  Projected F W N u s D t α
    (PreInterval f m (a+partStart w k i) (partWidth w k i))

noncomputable def partColumn (G : V → V → V → V) (t α a w k i : V) :=
  G (claimWord t α (a+partStart w k i) (partWidth w k i))

lemma interval_cover (pk : 0 < k) (hw : w ≤ k*q)
    (g : Projected F W N u s D t α (PreInterval f m a w) y) :
    ∃ i < q, PartEvent F W N u s D t α m f a w k i y := by
  obtain ⟨x,hx,⟨xm,lo,hi⟩,px⟩ := g
  obtain ⟨i,lt,left,right⟩ := parts_cover pk hw lo hi
  exact ⟨i,lt,x,hx,⟨xm,left,right⟩,px⟩

lemma Projector.parts_defined (R : Projector F N l u J s D T W) (cf : Compression m p f)
    (t α a w k : V) : 𝚺ᴬ₀.DefinableRel (PartEvent F W N u s D t α m f a w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have := cf.graph.1
  have := cf.graph.2
  unfold PartEvent Projected PreInterval partWidth
  definability

theorem IntervalBook.parts (book : IntervalBook F W N l u s D J m p B ω f G)
    (st : CubeStages N l u J) (ht : t ≤ J) (hα : α < D*D) (hp : a+w ≤ p) (k q : V) :
    FamilyTree (PartEvent F W N u s D t α m f a w k) (cubeBits l u t) (stageSize N u t) q B ω
      (partColumn G t α a w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := book.1.1
  have := book.1.2
  refine ⟨?_,fun i _ => book.read st ht hα (part_fit hp k i)⟩
  unfold partColumn claimWord partWidth
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes
