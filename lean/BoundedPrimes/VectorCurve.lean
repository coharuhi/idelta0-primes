import BoundedPrimes.TwoPoints
import BoundedPrimes.PackPair

/-! Lift the nonzero-parameter inverses to packed vectors. The length m is
an element of the model. The intended application uses m = 32. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P y t t' a b x x' : V}

namespace WordField

variable (F : WordField p)

def OnCurve (w m y t a b x : V) : Prop :=
  ∀ i < m, F.curve (slot w p y i) t (slot w p a i) (slot w p b i) = slot w p x i

instance on_curve_defined (w m y : V) : 𝚺ᴬ₀.DefinableRel₄ (F.OnCurve w m y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OnCurve curve
  definability

theorem curve_value (hp : Exponential w p) (hP : Exponential (w*m) P) (ht : t < p)
    (y a b : V) : ∃! x, x < P ∧ F.OnCurve w m y t a b x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i z => F.curve (slot w p y i) t (slot w p a i) (slot w p b i) = z
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G curve; definability
  obtain ⟨x, hx, e⟩ := slot_pack (F := G) hp hP (fun i _ =>
    ⟨_, F.curve_lt (slot_lt hp y i) ht (slot_lt hp a i) (slot_lt hp b i), rfl⟩)
  exact ⟨x, ⟨hx, e⟩, fun _ h => slot_ext hp hP h.1 hx
    (fun i hi => (h.2 i hi).symm.trans (e i hi))⟩

theorem vector_one_point (hp : Exponential w p) (hP : Exponential (w*m) P)
    (ht : t < p) (nt : t ≠ 0) (y b x : V) : ∃! a, a < P ∧ F.OnCurve w m y t a b x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun i z => F.curve (slot w p y i) t z (slot w p b i) = slot w p x i
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G curve; definability
  have unique (i : V) : ∃! a, a < p ∧ G i a :=
    F.curve_one_point (slot_lt hp y i) ht nt (slot_lt hp b i) (slot_lt hp x i)
  obtain ⟨a, ha, e⟩ := slot_pack (F := G) hp hP (fun i _ => (unique i).exists)
  exact ⟨a, ⟨ha,e⟩, fun u h => slot_ext hp hP h.1 ha (fun i hi =>
    (unique i).unique ⟨slot_lt hp u i,h.2 i hi⟩ ⟨slot_lt hp a i,e i hi⟩)⟩

theorem vector_two_points (hp : Exponential w p) (hP : Exponential (w*m) P)
    (ht : t < p) (ht' : t' < p) (nt : t ≠ 0) (nt' : t' ≠ 0) (ne : t ≠ t') (y x x' : V) :
    ∃! q, q < P*P ∧ F.OnCurve w m y t (q%P) (q/P) x ∧ F.OnCurve w m y t' (q%P) (q/P) x' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i a b => F.curve (slot w p y i) t a b = slot w p x i ∧
    F.curve (slot w p y i) t' a b = slot w p x' i
  have dr : 𝚺ᴬ₀.DefinableRel₃ R := by unfold R curve; definability
  have solve (i : V) := F.curve_two_points (slot_lt hp y i) ht ht' nt nt' ne
    (slot_lt hp x i) (slot_lt hp x' i)
  have ex (i : V) (_ : i < m) : ∃ a < p, ∃ b < p, R i a b := by
    obtain ⟨a, ha, b, hb, l, r, _⟩ := solve i
    exact ⟨a, ha, b, hb, l, r⟩
  obtain ⟨a, ha, b, hb, e⟩ := slot_pair hp hP ex
  apply pair_unique (R := fun u v => F.OnCurve w m y t u v x ∧ F.OnCurve w m y t' u v x')
  refine ⟨a, ha, b, hb, ⟨fun i hi => (e i hi).1, fun i hi => (e i hi).2⟩, ?_⟩
  rintro u hu v hv ⟨l,r⟩
  have eq (i : V) (hi : i < m) :
      slot w p u i = slot w p a i ∧ slot w p v i = slot w p b i := by
    obtain ⟨_, _, _, _, _, _, un⟩ := solve i
    have first := un _ (slot_lt hp u i) _ (slot_lt hp v i) (l i hi) (r i hi)
    have other := un _ (slot_lt hp a i) _ (slot_lt hp b i) (e i hi).1 (e i hi).2
    exact ⟨first.1.trans other.1.symm, first.2.trans other.2.symm⟩
  exact ⟨slot_ext hp hP hu ha (fun i hi => (eq i hi).1),
    slot_ext hp hP hv hb (fun i hi => (eq i hi).2)⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
