import BoundedPrimes.CurveScale
import BoundedPrimes.Horner

/-! A packed table of powers of c computed by field multiplication. This is a
short trace, separate from the partial graph of integer exponentiation. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K n c r i : V}

namespace WordField

variable (F : WordField p)

def Weights (w n c r : V) : Prop :=
  slot w p r 0 = 1 ∧ ∀ i < n, slot w p r (i+1) = F.mul c (slot w p r i)

theorem weights_exist (hp : Exponential w p) (hK : Exponential (w*n) K)
    (hc : c < p) : ∃ r < K*p, F.Weights w n c r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun (_ : V) a b => b = F.mul c a
  have d : 𝚺ᴬ₀.DefinableRel₃ R := by unfold R; definability
  have step : Transition R p := fun _ a ha =>
    ⟨_, ⟨F.closed.mul_lt _ hc _ ha, rfl⟩, fun _ e => e.2⟩
  obtain ⟨r, lr, start, run⟩ := block_run_exists step hp hK 0 F.closed.size le_rfl K le_rfl hK
  refine ⟨r, lr, ?_, ?_⟩
  · rw [slot_eq (k := w) (i := 0) (u := 1) (by simp), div_one, start]
  · intro j hj
    obtain ⟨v, le, hv⟩ := place_exists hK hj.le
    rw [slot_eq hv, slot_eq (next_place hv hp)]
    exact run j hj v le hv

lemma weights_nonzero (hp : Exponential w p) (hc : c < p) (nc : c ≠ 0)
    (h : F.Weights w n c r) : i ≤ n → slot w p r i ≠ 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction i using ISigma0.succ_induction
  · definability
  case zero => intro _; rw [h.1]; exact one_ne_zero
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [h.2 i lt]
    exact F.mul_ne_zero hc (slot_lt hp r i) nc (ih lt.le)

lemma reverse_step (h : F.Weights w n c r) (hi : i < n) :
    slot w p r (n-i) = F.mul c (slot w p r (n-(i+1))) := by
  have pos : 1 ≤ n-i := by
    apply (add_le_add_iff_right i).mp
    rw [sub_add_self_of_le hi.le, add_comm]
    exact succ_le_iff_lt.mpr hi
  rw [← Arithmetic.sub_sub]
  have e := sub_add_self_of_le pos
  exact (congrArg (slot w p r) e.symm).trans
    (h.2 _ (succ_le_iff_lt.mp (e.le.trans (sub_le_self n i))))

def Substitute (w n r a b : V) : Prop :=
  ∀ i < n, slot w p b i = F.mul (slot w p r (n-(i+1))) (slot w p a i)

instance substitute_defined (w n r : V) : 𝚺ᴬ₀.DefinableRel (F.Substitute w n r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Substitute
  definability

theorem substitution_permutation (hp : Exponential w p) (hK : Exponential (w*n) K)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r) :
    PermutationGraph K (F.Substitute w n r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  refine ⟨inferInstance, ?_, ?_⟩
  · intro a _
    let G := fun i b => b = F.mul (slot w p r (n-(i+1))) (slot w p a i)
    have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
    obtain ⟨b, hb, e⟩ := slot_pack (F := G) hp hK (fun i _ =>
      ⟨_, F.closed.mul_lt _ (slot_lt hp r _) _ (slot_lt hp a i), rfl⟩)
    exact ⟨b, ⟨hb,e⟩, fun _ z => slot_ext hp hK z.1 hb
      (fun i hi => (z.2 i hi).trans (e i hi).symm)⟩
  · intro b _
    let G := fun i a => slot w p b i = F.mul (slot w p r (n-(i+1))) a
    have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
    have nonzero (i : V) := F.weights_nonzero hp hc nc h (sub_le_self n (i+1))
    have total (i : V) (_ : i < n) : ∃ a < p, G i a := by
      obtain ⟨a, ⟨ha,eq⟩, _⟩ := F.solve_mul (slot_lt hp r _) (nonzero i) (slot_lt hp b i)
      exact ⟨a,ha,eq.symm⟩
    obtain ⟨a, ha, e⟩ := slot_pack hp hK total
    exact ⟨a, ⟨ha,e⟩, fun u z => slot_ext hp hK z.1 ha
      (fun i hi => F.cancel (slot_lt hp r _) (slot_lt hp u i) (slot_lt hp a i)
        (nonzero i) ((z.2 i hi).symm.trans (e i hi)))⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
