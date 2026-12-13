import BoundedPrimes.Forbidden
import BoundedPrimes.Greedy

/-!
An ordered set is given by its position function. The intersection
size counts positions of the later set that occur in the earlier one.
Both the word construction and the polynomial design use graph sets.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q w M B D e n T : V}

def Common (S : V → V → V) (w j l i : V) : Prop := ∃ v < w, S j i = S l v

structure Design (n w t e : V) (S : V → V → V) : Prop where
  bounded : Bounded₂ S
  formula : 𝚺ᴬ₀.DefinableFunction₂ S
  positions : ∀ j < n, Positions (S j) w t
  small : ∀ j < n, ∀ l < j, ∃ u < e, CountOf w (Common S w j l) u

def graphSet (Q : V) (f : V → V → V) (j i : V) := i*Q + f j i

lemma graph_eq {i v x y : V} (hx : x < Q) (hy : y < Q) :
    i*Q + x = v*Q + y ↔ i = v ∧ x = y := by
  constructor
  · intro eq
    have e : i = v := by
      have h := congrArg (fun z => z / Q) eq
      simpa only [div_mul_add _ _ hx, div_mul_add _ _ hy] using h
    subst v
    exact ⟨rfl, add_left_cancel eq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem graph_design {f : V → V → V} [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]
    (range : ∀ j < n, ∀ i < w, f j i < Q)
    (few : ∀ j < n, ∀ l < j, ∃ u < e, CountOf w (fun i => f j i = f l i) u) :
    Design n w (w*Q) e (graphSet Q f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (graphSet Q f) := by unfold graphSet; definability
  refine ⟨d.1, d.2, ?_, ?_⟩
  · intro j hj
    constructor
    · intro i hi
      have h := pack_lt (range j hj i hi) hi
      simpa only [graphSet, mul_comm, add_comm] using h
    · intro i hi v hv eq
      exact ((graph_eq (range j hj i hi) (range j hj v hv)).mp eq).1
  · intro j hj l hl
    obtain ⟨u, hu, count⟩ := few j hj l hl
    refine ⟨u, hu, Sums.congr count ?_⟩
    intro i hi
    have iff : (f j i = f l i) ↔ Common (graphSet Q f) w j l i := by
      constructor
      · intro eq
        exact ⟨i, hi, by simp only [graphSet, eq]⟩
      · rintro ⟨v, hv, eq⟩
        obtain ⟨rfl, e'⟩ := (graph_eq (range j hj i hi) (range l (hl.trans hj) v hv)).mp eq
        exact e'
    exact congrArg truthBit (propext iff)

noncomputable def wordSets (k Q w B z : V) :=
  graphSet Q (fun j => slot k Q (slot (k*w) B z j))

/-- The first design with explicit witnesses. B = Q^w, M = 2^w,
D = Q^(w-e), T = B^n. No count is taken over possible lists. -/
theorem first_design_explicit (h : CountRoom X a)
    (hq : Exponential k Q) (hb : Exponential (k*w) B)
    (hm : Exponential w M) (hd : Exponential (k*(w-e)) D)
    (ht : Exponential (k*w*n) T) (he : e ≤ w)
    (short : B ≤ (log X)^a) (masks : M ≤ (log X)^a) (rows : n ≤ (log X)^a)
    (space : n*(M*D) < B) :
    ∃ z < T, Design n w (w*Q) e (wordSets k Q w B z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨R, _, _, rank⟩ := mask_ranks h (hm.lt.le.trans masks) M
  let F := Forbidden R k Q w M e
  have bad (x : V) (_ : x < B) : ∃ u ≤ M*D, CountOf B (F x) u :=
    forbidden_count h hq hb hd he short masks rank x
  obtain ⟨z, ⟨hz, prev, _⟩, _⟩ := first_separated (greedy_list h hb ht rows short bad space)
  let f := fun j => slot k Q (slot (k*w) B z j)
  have d : DefinableBoundedFunction₂ f := by unfold f; definability
  have := d.1
  have := d.2
  refine ⟨z, hz, graph_design (f := f) (fun _ _ _ _ => slot_lt hq _ _) ?_⟩
  intro j hj l hl
  exact few_agreements h hm masks rank (prev j hj l hl)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
