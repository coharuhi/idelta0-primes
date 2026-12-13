import BoundedPrimes.ReduceLetter

/-! One reversed symbol block undoes exactly the small-cube walk on the remaining low bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

def ReverseSlots (s t z a : V) : Prop :=
  ∀ j < s, slot 4 16 z (s*t+j) = slot 4 16 a (s-(j+1))

instance reverse_slots_defined (s : V) : 𝚺ᴬ₀.DefinableRel₃ (ReverseSlots s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReverseSlots
  definability

lemma reverse_index (hi : i < s) : s-(i+1) < s ∧ s-((s-(i+1))+1) = i ∧
    s-i = (s-(i+1))+1 := by
  have e := sub_add_self_of_le (succ_le_iff_lt.mpr hi)
  have lt : s-(i+1) < s :=
    (lt_add_one _).trans_le ((add_le_add_right le_add_self _).trans_eq e)
  have r : s-i = s-(i+1)+1 := by
    apply add_right_cancel (b := i)
    rw [sub_add_self_of_le hi.le,add_assoc,add_comm 1 i,e]
  rw [← r]
  exact ⟨lt,by
    apply add_right_cancel (b := s-i)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,sub_add_self_of_le hi.le],rfl⟩

lemma segment_bound (ht : t < J) (hj : j < s) : s*t+j < s*J := by
  have top : s*(t+1) ≤ s*J := Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr ht)
  rw [mul_add,mul_one] at top
  exact (add_lt_add_right hj _).trans_le top

theorem WordPaths.reverse_segment (paths : WordPaths hn (s*J) T W)
    (part : WordPaths hm s U Y) (big : ShiftFamily l N T) (small : ShiftFamily r M U)
    (le : r ≤ l) (ht : t < J) (hx : x < N) (rev : ReverseSlots s t z a) :
    Y a s (W z (s*(t+1)) x % M) = W z (s*t) x % M := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := part.graph.1
  have := part.graph.2
  let v := W z (s*(t+1)) x % M
  have hv : v < M := mod_lt _ hm.range_pos
  have walk : ∀ i ≤ s, Y a i v = W z (s*t+(s-i)) x % M := by
    intro i
    induction i using ISigma0.succ_induction
    · definability
    case zero =>
      intro _
      rw [part.zero a v hv,sub_zero]
      unfold v
      rw [mul_add,mul_one]
    case succ i ih =>
      intro bound
      have hi := succ_le_iff_lt.mp bound
      obtain ⟨lt,eq,cut⟩ := reverse_index hi
      have e := rev _ lt
      rw [eq] at e
      rw [part.step a i hi v hv,ih hi.le,cut,← add_assoc,
        paths.step z _ (segment_bound ht lt) x hx,e,reduce_letter hn hm big small le _ (paths.range _ _ _),
        letter_involution hm small _ (mod_lt _ hm.range_pos)]
  simpa only [Arithmetic.sub_self,add_zero] using walk s le_rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes
