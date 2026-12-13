import BoundedPrimes.IntervalSplit

/-! Uniform estimates indexed by depth, projection label, lower endpoint and width. The injection is a bounded function on the domain interval. -/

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

structure Compression (m p : V) (f : V → V) : Prop where
  graph : DefinableBoundedFunction₁ f
  range : ∀ x < m, f x < p
  inj : ∀ x < m, ∀ y < m, f x = f y → x = y

def PreInterval (f : V → V) (m a w x : V) : Prop :=
  x < m ∧ a ≤ f x ∧ f x < a+w

lemma Compression.pre (cf : Compression m p f) (a w : V) :
    𝚺ᴬ₀.DefinablePred (PreInterval f m a w) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := cf.graph.1
  have := cf.graph.2
  unfold PreInterval
  definability

noncomputable def bookSize (J D p : V) := (J+D*D+p+1)^4

lemma book_fit (ht : t ≤ J) (hα : α < D*D) (hp : a+w ≤ p) :
    claimWord t α a w < bookSize J D p := by
  apply claim_fits
  · exact lt_succ_iff_le.mpr (ht.trans (le_self_add.trans le_self_add))
  · exact hα.trans_le (le_add_self.trans (le_self_add.trans le_self_add))
  · exact lt_succ_iff_le.mpr ((le_self_add.trans hp).trans le_add_self)
  · exact lt_succ_iff_le.mpr ((le_add_self.trans hp).trans le_add_self)

def BookEvent (F : WordField b) (W : V → V → V → V) (N u s D m : V)
    (f : V → V) (z : V) : V → Prop :=
  Projected F W N u s D (π₁ (π₁ z)) (π₂ (π₁ z))
    (PreInterval f m (π₁ (π₂ z)) (π₂ (π₂ z)))

def IntervalBook (F : WordField b) (W : V → V → V → V) (N l u s D J m p B ω : V)
    (f : V → V) (G : V → V → V → V) : Prop :=
  FamilyTree (BookEvent F W N u s D m f) (2*l) N (bookSize J D p) B ω G

theorem Projector.book (R : Projector F N l u J s D T W) (cf : Compression m p f)
    (fam : TestSupply (2*l) N (bookSize J D p) B ω) :
    ∃ G, IntervalBook F W N l u s D J m p B ω f G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have := cf.graph.1
  have := cf.graph.2
  apply fam
  unfold BookEvent Projected PreInterval
  definability

theorem IntervalBook.read (book : IntervalBook F W N l u s D J m p B ω f G)
    (st : CubeStages N l u J) (ht : t ≤ J) (hα : α < D*D) (hp : a+w ≤ p) :
    Estimates (Projected F W N u s D t α (PreInterval f m a w))
      (cubeBits l u t) (stageSize N u t) B ω (G (claimWord t α a w)) ∧
    SuffixOnly (cubeBits l u t) (stageSize N u t) (G (claimWord t α a w)) := by
  have fits : cubeBits l u t ≤ 2*l := Arithmetic.mul_le_mul_left (sub_le_self _ _)
  obtain ⟨e,r⟩ := book.2 _ (book_fit ht hα hp)
  refine ⟨?_,r.low_cube st.power (st.size ht) fits⟩
  apply (e.low_cube st.power (st.size ht) fits).relabel
  intro y _
  simp [BookEvent,claimWord]

noncomputable def bookRoot (G : V → V → V → V) (l u t α a w : V) :=
  G (claimWord t α a w) (cubeBits l u t) 0

end FFL.FirstOrder.Arithmetic.BoundedPrimes
