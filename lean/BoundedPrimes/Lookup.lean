import BoundedPrimes.Overlap

/-! A single n·E-bit string replaces every earlier output, where E = 2^e.
Only the proof that a suitable string exists uses P or the outside bits. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s R : V → V → V} {P A : V → Prop}
variable {n w t e S N M E D j l u x r c : V}

def Lookup (s R : V → V → V) (w M e E j c u l : V) : Prop :=
  ∃ a < E, Address s R w M e E j l u a ∧ digit (l*E+a) c = 1

def RowEntry (s R : V → V → V) (P : V → Prop) (w t M S e E j x l a : V) : Prop :=
  l < j ∧ ∃ r < S, Outside (s j) w t x r ∧
    ∃ u < M, Restricted s w M r j u ∧ Address s R w M e E j l u a ∧ OutputBit s P w M r l

def Reproduces (s R : V → V → V) (P : V → Prop) (w t M S e E j x c : V) : Prop :=
  ∀ r < S, Outside (s j) w t x r → ∀ u, Restricted s w M r j u →
    ∀ l < j, Lookup s R w M e E j c u l ↔ OutputBit s P w M r l

variable [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R]

instance lookup_defined [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s] (w M e E j c : V) :
    𝚺ᴬ₀.DefinableRel (Lookup s R w M e E j c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Lookup Address OverlapMask Common
  definability

theorem pack_entries [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s] [𝚺ᴬ₀.DefinablePred P]
    (hd : Exponential (n*E) D) (w t M S e j x : V) :
    ∃ c < D, ∀ l < n, ∀ a < E,
      digit (l*E+a) c = 1 ↔ RowEntry s R P w t M S e E j x l a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (RowEntry s R P w t M S e E j x) := by
    unfold RowEntry Outside Restricted Address OverlapMask Common
    definability
  let F := fun i => RowEntry s R P w t M S e E j x (i/E) (i%E)
  have f : 𝚺ᴬ₀.DefinablePred F := by unfold F; definability
  obtain ⟨c, ⟨hc, bits⟩, _⟩ := bit_comprehension (P := F) hd
  refine ⟨c, hc, ?_⟩
  intro l hl a ha
  have h : l*E+a < n*E := by simpa only [add_comm, mul_comm] using pack_lt ha hl
  simpa only [F, div_mul_add _ _ ha, mod_mul_add_of_lt _ _ ha] using bits _ h

theorem pack_overlap_tables [𝚺ᴬ₀.DefinablePred P] (d : Design n w t e s)
    (hj : j < n) (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (rank : ∀ m < M, MaskRank w m (R m)) (x S : V) :
    ∃ c < D, Reproduces s R P w t M S e E j x c := by
  have := d.bounded
  have := d.formula
  obtain ⟨c, hc, bits⟩ := pack_entries (s := s) (R := R) (P := P) hd w t M S e j x
  refine ⟨c, hc, ?_⟩
  intro r hr off u ru l hl
  constructor
  · rintro ⟨a, ha, addr, bit⟩
    obtain ⟨_, r', _, off', v, _, rv, addr', out⟩ := (bits l (hl.trans hj) a ha).mp bit
    have same : Outside (s j) w t r' r := fun i hi out =>
      (off' i hi out).symm.trans (off i hi out)
    exact (addr'.earlier addr hm d hj hl rank rv ru same P).mp out
  · intro out
    obtain ⟨a, addr, _⟩ := address_unique (s := s) (R := R) hm he j l u
    exact ⟨a, addr.1, addr, (bits l (hl.trans hj) a addr.1).mpr
      ⟨hl, r, hr, off, u, ru.1, ru, addr, out⟩⟩

/-- Apply the original test with a supplied prefix table and suffix.
Every table string is legal, regardless of how its bits were produced. -/
def Supplied (s R : V → V → V) (A : V → Prop) (n w N M e E j c y u : V) : Prop :=
  ∃ v < N, A v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < j ∧ Lookup s R w M e E j c u l) ∨ (¬l < j ∧ digit l y = 1))

omit [Bounded₂ R] [𝚺ᴬ₀.DefinableFunction₂ R] in
theorem Reproduces.test (h : Reproduces s R P w t M S e E j x c)
    (hr : r < S) (off : Outside (s j) w t x r) (ru : Restricted s w M r j u)
    (A : V → Prop) (n N y : V) :
    Supplied s R A n w N M e E j c y u ↔ SeedTest s P A n w N M j y r := by
  have replace (l : V) : (l < j ∧ Lookup s R w M e E j c u l) ↔
      (l < j ∧ OutputBit s P w M r l) :=
    and_congr_right (fun hl => h _ hr off _ ru _ hl)
  simp only [Supplied, SeedTest, Hybrid, replace]
  exact ⟨fun ⟨v, l, a, b⟩ => ⟨v, l, ⟨l, b⟩, a⟩, fun ⟨v, l, ⟨_, b⟩, a⟩ => ⟨v, l, a, b⟩⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
