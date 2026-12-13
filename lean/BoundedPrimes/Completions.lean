import BoundedPrimes.Rank
import BoundedPrimes.Word

/-!
Count the completions of a word on Q-ary coordinates. Digit 1 of the
mask marks a free coordinate. The induced bijection uses ranks and
packs whole symbols, so the alphabet width can be a model element.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X k Q w B C m x y u : V} {r : V → V}

def Fits (k Q w x m y : V) : Prop :=
  ∀ i < w, digit i m ≠ 1 → slot k Q y i = slot k Q x i

def Fills (k Q w x m : V) (r : V → V) (u y : V) : Prop :=
  Fits k Q w x m y ∧
  ∀ i < w, digit i m = 1 → slot k Q y i = slot k Q u (r i)

instance fits_defined (k Q w x : V) : 𝚺ᴬ₀.DefinableRel (Fits k Q w x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Fits
  definability

instance fills_defined [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r] (k Q w x m : V) :
    𝚺ᴬ₀.DefinableRel (Fills k Q w x m r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Fills
  definability

theorem fill_word [Bounded₁ r] [𝚺ᴬ₀.DefinableFunction₁ r]
    (hq : Exponential k Q) (hb : Exponential (k*w) B) (x m : V) (u : V) :
    ∃! y, y < B ∧ Fills k Q w x m r u y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i v => (digit i m ≠ 1 → v = slot k Q x i) ∧
                        (digit i m = 1 → v = slot k Q u (r i))
  have d : 𝚺ᴬ₀.DefinableRel F := by unfold F; definability
  have total (i : V) (_ : i < w) : ∃ v < Q, F i v := by
    by_cases h : digit i m = 1
    · exact ⟨_, slot_lt hq u (r i), by simp [F, h]⟩
    · exact ⟨_, slot_lt hq x i, by simp [F, h]⟩
  obtain ⟨y, hy, hit⟩ := slot_pack hq hb total
  refine ⟨y, ⟨hy, fun i hi => (hit i hi).1, fun i hi => (hit i hi).2⟩, ?_⟩
  rintro z ⟨hz, off, on⟩
  apply slot_ext hq hb hz hy
  intro i hi
  by_cases e : digit i m = 1
  · exact (on i hi e).trans ((hit i hi).2 e).symm
  · exact (off i hi e).trans ((hit i hi).1 e).symm

theorem unfill_word (hq : Exponential k Q) (hr : MaskRank w m r)
    (hc : Exponential (k*r w) C) (hy : Fits k Q w x m y) :
    ∃! u, u < C ∧ Fills k Q w x m r u y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have run : Running w (fun i => digit i m) r := hr
  have := run.bounded
  have := run.formula
  let F := fun j v => ∃ i < w, digit i m = 1 ∧ r i = j ∧ slot k Q y i = v
  have d : 𝚺ᴬ₀.DefinableRel F := by unfold F; definability
  have total (j : V) (hj : j < r w) : ∃ v < Q, F j v := by
    obtain ⟨i, hi, bit, eq⟩ := hr.surjective hj
    exact ⟨_, slot_lt hq y i, i, hi, bit, eq, rfl⟩
  obtain ⟨u, hu, hit⟩ := slot_pack hq hc total
  have on (i : V) (hi : i < w) (bit : digit i m = 1) :
      slot k Q y i = slot k Q u (r i) := by
    obtain ⟨j, hj, bj, e, eq⟩ := hit _ (hr.strict hi le_rfl bit)
    rwa [hr.injective hj hi bj bit e] at eq
  refine ⟨u, ⟨hu, hy, on⟩, ?_⟩
  rintro z ⟨hz, _, on'⟩
  apply slot_ext hq hc hz hu
  intro j hj
  obtain ⟨i, hi, bit, rfl⟩ := hr.surjective hj
  exact (on' i hi bit).symm.trans (on i hi bit)

theorem completion_count (h : CountRoom X a) (hq : Exponential k Q)
    (hb : Exponential (k*w) B) (short : B ≤ (log X)^a) (hr : MaskRank w m r)
    (hc : Exponential (k*r w) C) (x : V) :
    CountOf B (Fits k Q w x m) C := by
  have run : Running w (fun i => digit i m) r := hr
  have := run.bounded
  have := run.formula
  have small := (hc.monotone_le hb (Arithmetic.mul_le_mul_left hr.bound)).trans short
  exact count_image (G := Fills k Q w x m r) h small short
    (fun u _ => fill_word hq hb x m u) (fun _ _ _ _ e => e.1)
    (fun _ _ e => unfill_word hq hr hc e)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
