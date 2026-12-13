import BoundedPrimes.Pools

/-! Local verification by closure. Every listed fact must have a reason
whose premises are in the same list. Soundness will use decreasing widths. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

abbrev Inference (V : Type*) := (V → Prop) → V → Prop

def PositiveRule (R : Inference V) : Prop :=
  ∀ {P Q : V → Prop}, (∀ x, P x → Q x) → ∀ v, R P v → R Q v

def Stored (k Q A n : V) (P : V → Prop) : Prop :=
  ∃ l ≤ n, ∃ c < A, P = InPool k Q l c

def Justified (R : Inference V) (P : V → Prop) : Prop := ∀ v, P v → R P v

def Supports (R : Inference V) (k Q A n : V) (P : V → Prop) : Prop :=
  ∃ F, Stored k Q A n F ∧ Justified R F ∧ ∀ x, P x → F x

def Certified (R : Inference V) (k Q A n v : V) : Prop :=
  ∃ l ≤ n, ∃ c < A, (∀ i < l, R (InPool k Q l c) (slot k Q c i)) ∧ InPool k Q l c v

variable {k Q A L m n v : V} {P F : V → Prop} {R : Inference V}

theorem certified_iff :
    Certified R k Q A n v ↔ Supports R k Q A n (fun x => v = x) := by
  constructor
  · rintro ⟨l, hl, c, hc, ok, hit⟩
    refine ⟨_, ⟨l, hl, c, hc, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ok i hi
    · rintro _ rfl
      exact hit
  · rintro ⟨_, ⟨l, hl, c, hc, rfl⟩, ok, hit⟩
    exact ⟨l, hl, c, hc, fun i hi => ok _ ⟨i, hi, rfl⟩, hit _ rfl⟩

lemma Stored.union (hp : Stored k Q A m P) (hf : Stored k Q A n F)
    (hq : Exponential k Q) (ha : Exponential (k*L) A) (le : m+n ≤ L) :
    Stored k Q A (m+n) (fun v => P v ∨ F v) := by
  obtain ⟨s, hs, c, _, rfl⟩ := hp
  obtain ⟨t, ht, d, _, rfl⟩ := hf
  have len := add_le_add hs ht
  obtain ⟨z, hz, eq⟩ := pool_union hq ha (len.trans le) c d
  exact ⟨_, len, z, hz, funext (fun x => propext (eq x).symm)⟩

lemma Stored.single (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : 1 ≤ L) (hv : v < Q) : Stored k Q A 1 (fun x => v = x) := by
  have l : Q ≤ A := hq.monotone_le ha (le_mul_self_of_pos_right (pos_iff_one_le.mpr le))
  exact ⟨1, le_rfl, v, lt_of_lt_of_le hv l, funext (fun x => propext (pool_single k hv x).symm)⟩

lemma Supports.union (hp : Supports R k Q A m P) (hf : Supports R k Q A n F)
    (mono : PositiveRule R) (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : m+n ≤ L) : Supports R k Q A (m+n) (fun v => P v ∨ F v) := by
  obtain ⟨P', sp, lp, cp⟩ := hp
  obtain ⟨F', sf, lf, cf⟩ := hf
  refine ⟨_, sp.union sf hq ha le, ?_, fun x h => h.imp (cp x) (cf x)⟩
  intro x h
  exact h.elim (fun a => mono (fun _ => Or.inl) _ (lp _ a))
    (fun a => mono (fun _ => Or.inr) _ (lf _ a))

lemma Supports.append (hp : Supports R k Q A m P)
    (mono : PositiveRule R) (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : m+1 ≤ L) (hv : v < Q) (step : R P v) :
    Certified R k Q A (m+1) v := by
  obtain ⟨F', sf, lf, cf⟩ := hp
  rw [certified_iff]
  refine ⟨_, sf.union (Stored.single hq ha (le_trans le_add_self le) hv) hq ha le,
    ?_, fun _ => Or.inr⟩
  rintro x (h | rfl)
  · exact mono (fun _ => Or.inl) _ (lf _ h)
  · exact mono (fun i a => Or.inl (cf i a)) _ step

theorem Certified.reason (hv : Certified R k Q A n v) (mono : PositiveRule R) :
    R (Certified R k Q A n) v := by
  obtain ⟨l, hl, c, hc, h, i, hi, rfl⟩ := hv
  exact mono (fun _ a => ⟨l, hl, c, hc, h, a⟩) _ (h i hi)

lemma Certified.weaken (h : Certified R k Q A m v) (le : m ≤ n) : Certified R k Q A n v := by
  obtain ⟨l, hl, rest⟩ := h
  exact ⟨l, hl.trans le, rest⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
