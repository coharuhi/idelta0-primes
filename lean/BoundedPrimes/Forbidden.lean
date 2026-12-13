import BoundedPrimes.Completions
import BoundedPrimes.Cover

/-!
Forbidden candidates in the first design. A witness mask may designate
any set of free positions of size at most w-e. There is no need to trim
a larger set of agreements down to exactly e positions.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q w M B D e x y m : V} {R : V → V → V}

def Forbidden (R : V → V → V) (k Q w M e x y : V) : Prop :=
  ∃ m < M, R m w + e ≤ w ∧ Fits k Q w x m y

def Agrees (k Q x y i : V) : Prop := slot k Q y i = slot k Q x i

instance agrees_defined (k Q x y : V) : 𝚺ᴬ₀.DefinablePred (Agrees k Q x y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Agrees
  definability

instance forbidden_defined [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R] (k Q w M e : V) :
    𝚺ᴬ₀.DefinableRel (Forbidden R k Q w M e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Forbidden Fits
  definability

/-- One previous word excludes at most M·D candidates, where M = 2^w
and D = Q^(w-e). The union ranges over all masks, including empty ones. -/
theorem forbidden_count [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]
    (h : CountRoom X a) (hq : Exponential k Q) (hb : Exponential (k*w) B)
    (hd : Exponential (k*(w-e)) D) (he : e ≤ w)
    (short : B ≤ (log X)^a) (hm : M ≤ (log X)^a)
    (rank : ∀ m < M, MaskRank w m (R m)) (x : V) :
    ∃ u ≤ M*D, CountOf B (Forbidden R k Q w M e x) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun m y => R m w + e ≤ w ∧ Fits k Q w x m y
  have d : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  have f : 𝚺ᴬ₀.DefinablePred (fun y => Forbidden R k Q w M e x y) := by definability
  obtain ⟨u, hu, _⟩ := count_exists (P := fun y => Forbidden R k Q w M e x y) h short
  refine ⟨u, count_cover (G := G) h hm short ?_ hu (fun _ _ hit => hit), hu⟩
  intro m lm
  by_cases b : R m w + e ≤ w
  · have l : R m w ≤ w-e := (add_le_add_iff_right e).mp (by rwa [sub_add_self_of_le he])
    obtain ⟨C, lc, hc⟩ := place_exists hd l
    refine ⟨C, lc, ?_⟩
    simpa only [G, b, true_and] using completion_count h hq hb short (rank m lm) hc x
  · exact ⟨0, Arithmetic.zero_le _, count_none (fun _ _ hit => b hit.1)⟩

/-- The mask of all disagreements certifies the exact complement count. -/
theorem disagreement_count (hm : Exponential w M) (rank : ∀ m < M, MaskRank w m (R m))
    (k Q x y : V) :
    ∃ m < M, Fits k Q w x m y ∧
      ∀ u, CountOf w (Agrees k Q x y) u → R m w + u = w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => ¬Agrees k Q x y i
  have d : 𝚺ᴬ₀.DefinablePred P := by unfold P; definability
  obtain ⟨m, ⟨lm, spec⟩, _⟩ := bit_comprehension (P := P) hm
  refine ⟨m, lm, fun i hi ne => Classical.byContradiction (fun h => ne ((spec i hi).mpr h)), ?_⟩
  intro u hu
  have run : Running w (fun i => digit i m) (R m) := rank m lm
  have one : Sums w (fun _ => 1) w := by simpa using sum_constant w 1
  apply Sums.unique _ one
  apply (run.sums.add hu).congr
  intro i hi
  by_cases hit : Agrees k Q x y i
  · have bit : digit i m = 0 := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
      (fun h => (spec i hi).mp h hit)
    simp [bit, truthBit, hit]
  · simp [truthBit, hit, (spec i hi).mpr hit]

theorem few_agreements (h : CountRoom X a) (hm : Exponential w M)
    (small : M ≤ (log X)^a) (rank : ∀ m < M, MaskRank w m (R m))
    (ok : ¬Forbidden R k Q w M e x y) :
    ∃ u < e, CountOf w (Agrees k Q x y) u := by
  obtain ⟨u, hu, _⟩ := count_exists (P := Agrees k Q x y) h (hm.lt.le.trans small)
  obtain ⟨m, l, fits, exactCount⟩ := disagreement_count hm rank k Q x y
  refine ⟨u, lt_of_not_ge (fun ge => ok ⟨m, l, ?_, fits⟩), hu⟩
  exact le_trans (add_le_add_right ge _) (exactCount u hu).le

end FFL.FirstOrder.Arithmetic.BoundedPrimes
