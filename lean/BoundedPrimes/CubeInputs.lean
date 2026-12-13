import BoundedPrimes.Overlap

/-! A seed enumeration on one subcube visits each current input exactly once.
Both intervals here can be nonstandard. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {s : V → V → V} {w t S M j x : V} {f : V → V}

structure Slice (s : V → V → V) (w t S M j x : V) (f : V → V) : Prop where
  bounded : Bounded₁ f
  formula : 𝚺ᴬ₀.DefinableFunction₁ f
  into : ∀ i < M, f i < S ∧ Outside (s j) w t x (f i)
  onto : ∀ r < S, Outside (s j) w t x r → ∃! i, i < M ∧ f i = r

theorem insert_input [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    (hs : Positions (s j) w t) (ht : Exponential t S) (x : V)
    {u : V} (hu : u < M) :
    ∃! r, r < S ∧ Outside (s j) w t x r ∧ Restricted s w M r j u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => (∃ k < w, s j k = i ∧ digit k u = 1) ∨
    (¬∃ k < w, s j k = i) ∧ digit i x = 1
  have d : 𝚺ᴬ₀.DefinablePred F := by unfold F; definability
  obtain ⟨r, ⟨hr, bits⟩, _⟩ := bit_comprehension (P := F) ht
  have off : Outside (s j) w t x r := by
    intro i hi h
    apply digit_same
    rw [bits i hi]
    refine ⟨fun hit => Or.inr ⟨h, hit⟩, ?_⟩
    rintro (⟨k, hk, eq, _⟩ | ⟨_, hit⟩)
    · exact (h ⟨k, hk, eq⟩).elim
    · exact hit
  have inside : Restricted s w M r j u := by
    refine ⟨hu, ?_⟩
    intro k hk
    rw [bits _ (hs.inside k hk)]
    refine ⟨fun hit => Or.inl ⟨k, hk, rfl, hit⟩, ?_⟩
    rintro (⟨l, hl, eq, hit⟩ | ⟨h, _⟩)
    · rwa [hs.inj l hl k hk eq] at hit
    · exact (h ⟨k, hk, rfl⟩).elim
  refine ⟨r, ⟨hr, off, inside⟩, ?_⟩
  rintro r' ⟨hr', off', inside'⟩
  apply word_ext ht hr' hr
  intro i hi
  by_cases h : ∃ k < w, s j k = i
  · obtain ⟨k, hk, rfl⟩ := h
    exact (inside'.2 _ hk).symm.trans (inside.2 _ hk)
  · rw [← off' _ hi h, ← off _ hi h]

theorem Slice.inputs [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    (slice : Slice s w t S M j x f) (hs : Positions (s j) w t)
    (ht : Exponential t S) {u : V} (hu : u < M) :
    ∃! i, i < M ∧ Restricted s w M (f i) j u := by
  obtain ⟨r, ⟨hr, off, res⟩, un⟩ := insert_input hs ht x hu
  obtain ⟨i, ⟨hi, eq⟩, uniq⟩ := slice.onto r hr off
  refine ⟨i, ⟨hi, by rwa [eq]⟩, ?_⟩
  rintro k ⟨hk, h⟩
  exact uniq k ⟨hk, un _ ⟨(slice.into _ hk).1, (slice.into _ hk).2, h⟩⟩

/-- Count a predicate on the current words and transfer to the seed enumeration. -/
theorem Slice.count [Bounded₂ s] [𝚺ᴬ₀.DefinableFunction₂ s]
    {a : ℕ} {X : V} (slice : Slice s w t S M j x f)
    (hs : Positions (s j) w t) (ht : Exponential t S) (hm : Exponential w M)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (P : V → Prop) [𝚺ᴬ₀.DefinablePred P] (G : V → Prop)
    (matchval : ∀ i < M, ∀ u, Restricted s w M (f i) j u → (P u ↔ G i)) :
    ∃ v, CountOf M P v ∧ CountOf M G v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := slice.bounded
  have := slice.formula
  let B := fun u i => Restricted s w M (f i) j u
  have d : 𝚺ᴬ₀.DefinableRel B := by unfold B Restricted; definability
  have := (bit_defined P).1
  have := (bit_defined P).2
  obtain ⟨v, h, _⟩ := count_exists (P := P) room short
  refine ⟨v, h, sum_reindex (P := B) h room.pos (c := 0) room.cutoff_le short short
    (fun u _ => room.bit (P u)) (fun _ hu => slice.inputs hs ht hu) ?_ ?_⟩
  · intro i _
    obtain ⟨u, h, un⟩ := restricted_unique s hm (f i) j
    exact ⟨u, ⟨h.1, h⟩, fun _ l => un _ l.2⟩
  · intro u _ i hi b
    exact congrArg truthBit (propext (matchval i hi u b))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
