import BoundedPrimes.ReverseSegment

/-! Extend the proposed word in a single bounded packing operation. Only the earlier symbols have to be retained. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

def Earlier (s t z z' : V) : Prop :=
  ∀ i < s*t, slot 4 16 z i = slot 4 16 z' i

lemma Earlier.shorten (eq : Earlier s t z z') (hi : i ≤ t) :
    Earlier s i z z' := fun j hj => eq j (hj.trans_le (Arithmetic.mul_le_mul_left hi))

lemma Earlier.copy (eq : Earlier s t z z') (hi : i < t) (rev : ReverseSlots s i z a) :
    ReverseSlots s i z' a := by
  intro j hj
  exact (eq _ (segment_bound hi hj)).symm.trans (rev j hj)

theorem append_reverse (hD : Exponential (4*(s*J)) D) (ht : t < J) (z a : V) :
    ∃ z' < D, Earlier s t z z' ∧ ReverseSlots s t z' a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i y => (i < s*t ∧ y = slot 4 16 z i) ∨
    (¬i < s*t ∧ y = slot 4 16 a (s-(i-s*t+1)))
  have d : 𝚺ᴬ₀.DefinableRel P := by unfold P; definability
  have ex (i : V) (_ : i < s*J) : ∃ y < 16, P i y := by
    by_cases e : i < s*t
    · exact ⟨_,slot_lt word_radix z i,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,slot_lt word_radix a _,.inr ⟨e,rfl⟩⟩
  obtain ⟨z',hz',g⟩ := slot_pack word_radix hD ex
  refine ⟨z',hz',?_,?_⟩
  · intro i hi
    have l := hi.trans_le (Arithmetic.mul_le_mul_left ht.le)
    exact ((g i l).resolve_right (fun h => h.1 hi)).2.symm
  · intro j hj
    have e := (g _ (segment_bound ht hj)).resolve_left
      (fun h => (show s*t ≤ s*t+j from le_self_add).not_gt h.1)
    rw [e.2,add_sub_self']

theorem WordPaths.earlier (paths : WordPaths hn (s*J) T W)
    (hx : x < N) (ht : t ≤ J) (eq : Earlier s t z z') :
    W z (s*t) x = W z' (s*t) x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have g : ∀ i ≤ s*t, W z i x = W z' i x := by
    intro i
    induction i using ISigma0.succ_induction
    · definability
    case zero => intro _; rw [paths.zero z x hx,paths.zero z' x hx]
    case succ i ih =>
      intro bound
      have hi := succ_le_iff_lt.mp bound
      have top := hi.trans_le (Arithmetic.mul_le_mul_left ht)
      rw [paths.step z _ top x hx,paths.step z' _ top x hx,eq i hi,ih hi.le]
  exact g _ le_rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes
